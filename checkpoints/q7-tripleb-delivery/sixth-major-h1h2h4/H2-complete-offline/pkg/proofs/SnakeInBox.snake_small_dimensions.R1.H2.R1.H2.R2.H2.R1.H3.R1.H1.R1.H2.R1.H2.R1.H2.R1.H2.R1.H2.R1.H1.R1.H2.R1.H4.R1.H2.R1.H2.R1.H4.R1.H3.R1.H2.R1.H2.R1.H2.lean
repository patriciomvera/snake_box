import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbf57723a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdcdb2362)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1be36c6b8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xee1a433863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d439865) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e634c59873)) (.fork (leaf 0x19623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc3a873) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb6565234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac3182b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b875) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd259d338)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12a824)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xca58d240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe5dc4250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d875) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xca18c22825) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023c4748b1)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x122894)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10815d) (leaf 0xe9dcc252)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe45c124e)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb8569236)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf15db256)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19a3144684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644b889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12781e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c436851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb4561234)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xeddd4254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x121812)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba36c668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61dc39833) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbd5732e4)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61b435863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0xcf597242)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xd219c31827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea39452865)) (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x124818)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x13225c4a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646b899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13583a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c437851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xecdd2254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe65c5388)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61dc39863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1181cb)) (.fork (leaf 0x1ca1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd159b244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12223c46889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeadce252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 16 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12222408809)) (.fork (leaf 0x17a2844e88d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646b859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c69873)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd55a3246)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c428831) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb5563234)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744681d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcd593242)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x104147) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11d80a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12d82a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2ec568ab)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1962ac45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd65a5348)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb6d66234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a8a4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x19222424809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1cb)) (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f44087d)) (.fork (leaf 0x15629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4688b1)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd0d9a244)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea5cd252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x18620c21803)) (.fork (leaf 0x17a2844e895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c1380)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61d439863) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644b889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb4d62234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121892)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x101147) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf5de4258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xea19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xda1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdedb624c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1c23746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe95cb252)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1a433863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1722dc5a8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124898)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb7d68236)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1498e2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c69897)) (.fork (leaf 0xf21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4781f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xeb5cf252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433847) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c698cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239462865)) (.fork (leaf 0xf21d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43584d) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394568a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x19623445883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4246)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb5d64234)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0xeedd63aa)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcdd94242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11718d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xde1b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ac5104289948a07da143c22b027607e2142c1b701de00cc0714283893e0cac179428183ae01f2063ca0b0cb6031c32c427f835a0bb213ec861141d09ee115822484f308b407742778cf619f4511427592b225544a9895701e219d433b8a2284e738544ad8e1684e31c74511426f83e628fc0fb42698d021a0c51141e39096078a133c6cd0e821e2a131c80501d9097e424825e84c31aa4076425f900a22e2122c7a10489080e72d8e5d040626fc50742558f6a1cec3c7424f913e226407842458d921edc3c6423f8fbe08f629c8370846723b4119423b986a312a11ccc7f0462320211bc7ef046b221c54d888081ff03fc50542338f8627f2111ce450226391a10fc7ef1289087670a8e1712ca259c0784101941609ac080421b8202282a07dca0b148e03ea04fc09f0c22282a10ccd6d1b01085e6ec810f1bb5083e733820e842b06fc440421389a20afa108c4cb0609046e08d8e70841f046c737420d92aa254c511420b9296284a104c65d1526197a0fec1fd1419081e265830683f727940fd42059c2a117470b42039cb614ec72e411b9cd6046c73642018e861d0407641ff839a268a0fec9d903f71ab43b341ed908a210c076415782ae07ae3f88a1283d31e840ef41e78f6e1e320f2ca0d0e7627643b341e3909203b20f0c73b142d027e04f86131419077e469864083bb21f406e888283b328340a4822683a7221455b8882839f26a450b41cd9212242c07641cb93ae285a0e3c8e311ce288a0dfc88d037d071646588c51445070619d833d01d506fe44880f083771c2c5508704836f041408380ee83630cd419880ea835f209c45e41ad861e0c5407741ab9d1a3a720a5c14b19c506a60a58ce0834f052c66f41a3829633720cac14b19b5048e0918bfa8327048c5fc418f82462fda0c3c12317e906160918bf2825f04bc5f64183825e2faa0c0c12f17d105fe0978be682fb04bc5f2413382662f3a0bdc133179905a60998bca82cf04cc5e4416582662f1a0b1c00b177d05160a28b6e82c305145b6415f828a2daa0aec14516d102960528b4e826f04dc59f415b826e2cf209cc139166104a609c8b2e824b2c840928129162505660928b0e82af281c15c41558d461c220a8c0fb1415053e67c87f119f5052e66b800119b1007e50580f7003e03f20a3c2eb004a0bca09ecb47169202562fe8095141d04ce5e18109178904be5f08be302571abc3588a0d02aa284a093cbd114aa2f4a091cbef021a2fc2090cbaf175a293c5c2400b96e6002c0968145175204845af8b6f16fe002c0a280a5175204845d58b9117262e145bd8b6d028e2d72090cb9b17322d545248b568017052c0a7814516e204b45b1813d16a604dc5a281330246049c095812f0242002c74d8e9915a9002e0058ae282430484578412f825e2bea095c12b1611049e0938b188247048c594413382662cda0a7cb731705052e0a2812d014a2e545cb8b8516e62dfc5b78b61028f2d3c5a38a43169104960928afd01e62bfa092c125160105165b2810b16cd04b6052813d16a102960a28147025a04a40928b23164a2c745888b13161a2c040528afe828f04e45994145826e2d0209ec13d027204cc59a413d826e2d0a09ccb2b00062cb209bcb3901ea2cea099c123025a2c9a091c12702462c5a093c12b024e2c1a095c12f02562be2097c12f02663a6474b8ad28267002c570412f82422bba096c12302522c52091c12702462c12093c12b024e2bda095c12b025a3a5c74a8ad0825b002c56f412b82422bb2094c123024a2c0a091c12702462bd2093c12702523a547498ace8253002c56e412782422baa092c12315e604940938e911d1e2b2a093c00b15b104960908ae68247048c0928e931d222b32092c00b15b5048e5748121940e2b92005ca0315ad00260048a8d0015047e0048a8b0015046e0048a890015044e0048a870015043e0048a7d0015001e0048a6f001500160028a33000d04360028a31000d042e0028a2f000d000e0028a2d000d00060008a2b000504260008a29000503d60008a27000503ce0008a25000503c65048a05143d03be5038a03143903b65028a09143503ae5018a07143103a60058a010011039e400800681cb1ff400340e18ff2001a06ec7f7000d03663f9800681ab1f5c00140d38fa6000a068c6c5000d033e35c8006819b187400340c98c32001a063c617000d03162ec80068167174c00340b18ba2001a057c5cf000d02b62e680068157168c00140a98b42000a053c59f000502962cd80028147001c2cb80048143001c2ca80048133001c2c98004811b001c2c88004810f001c2c780048107000c2c6800080ff000c2c5800080f7000c2c4800080f3000c2c3800080ef000c2c2800080eb15cc00440738ab20022038c2d5000901be169800480db0b44002406b85960012034c2c90009019e163800480cb0b14002406382d20012030c1670009017e0ae800480bb02cc002405b8162001202cc0af0009015e056800480ab02ac002404f81520012020c0a5000900fe051800480770284002403780da0002014c06500090096030800480470174002402180b6001200fc057000900760028023000d006e0028021000d0066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x31320c2c17d030a30da0bec16502fa308a0b2c17502ca3042013c0f30096009a002c71b039200120c9c6d50f6e1e22092c125032504f60928b9f027a0ab45da4175824a05d40d58ba08407088c101435786ae080a1c2ce131c450e0e7088e228703384c710437d9c2238821bccdef1c010dde6f78dfe86eb36f40d443739b2e36b21b8cd951b590dbe6cb8daa86db35b46c1436b9a8a356a1b4cd471ab90d960c78d30829732940a54363994e052a1b0cc7d19210d7e63e8c9286bb314c632400b8016310a1adc00b1881064e5cf8174824b064c0928b7883272dd45c541459cea05120c1ce73028905ee73a8e7882b339cc73c4137826e30aa09cc1371851002e09b800b185904de0ac817b0326060c09c813717b905660ac8c1686b3056460a41459cee051208dce690235080e72b8202858f394c16342239c5e088a1abce2d04450aae71582aa855f38a415541a99b9606a20d3cdc9034d085e6e38217055e374a10bc2171bbd0d566c383539ae60d466b1834f9a9a0d3669b82bb829e348a0c7ccf5031d061e6798186830333bc0c042b399d605fa0a7c00705760acc674814f19f90ace1598d0a8577345468b414b9972052a0b3ccb702cd0576659815c832b32bc0ad4007869606540038cad057632fa003c00719990d2e64b834999060d1e636834598ae0d0e62482b59866061660f817d82ca30320bacbb3027905961568175030a05f45ea8bb102c905d60ba8c00855b2e740d5cb75170d04a6586812882c32c2c0944145835605140b08e82828b051474541ab83560ab40b08e80855b051474442238446390c1568e388447088c72642ab855639041568e368557088c72541a983520abc6eb41a9842e378a0d3c1a7055e37520d3c2171bc1068e0d182af1ba1068e10b8ddc831f063c0d1814f1a09068e1598d12831f345468f4187830e063c0a78d02831f0acc68841879a2a34720c0c181030e053c68041878566343a0c0cd151a3505fe0bf8181029e33fa0c0c2b31a1905fe68a8d188297052c0bf82bb198d05fe0038cd482cf06a40b382bb1989059e0038cd282bb069c0ae82bb198505760038cd082b7068c0ad82bb1981056e0038cce82b305640c7813917b206020acc175180904f609e818702fe059c5eb413d82ea300a094c15d055604f40ad812902b20ad21a0ce3b099a38f219fcdc31b820cfc6e083c11b850cfe4678a0e867b23c41ec8a0a84e3223c4458271037d0a0607a809d05010a7e07a85ed0bcd0a36386829e85131edc3c4407d81ea02dc04e807c84ef08ac09d8289050d09d61468a168467254c4aa827704e900260048232867703d42f3419d8c862a5c324411f8766047c25585650ae903fe0ce8a53033d03ee07d80fe816b042c05a43398ede283219bc371141d0cc600087d8864f253c50943259292284a191c94514250c864a68a12863f047c2ba431b821618a218cc867141d0c5e4318a0e821f043c47c430d86de283a180c379141d0bfe08783e085fb0ddc50742fb81ea01f217cc0f3004d05ae086816a8227044c26f42f7892e2852084c1090d1d08861108a0c844b089450642e9801227f2173c9a3142d0b964d58a1685b7269c50b42d9934a285a07cc0f9141503de07b8a0a85af197450542d581ea179a0b4c6611415057e32c8a0a827305a40af8bb702422eb45d78bb90cda2e6c5cf8b8916e604e20afc15f05aa057c5b9813917162dd40ae82ab027a056c09482b502b22c2c51b8b0c85ab2e145c48b730271093e6cc824f1b350b4e3c58aa50f1d099e3d0826685a3285c4ec873b052d0b3e06180c101d50b3645b8ab911790b2e617871518610b261f680ea81fb03f450541558e1a055215ac2b5163d080e1018e60858f080c72f415f82be2e9209ec13d16950aae1558b58850708b411580ef053a0a0c17942c583ea295c0fc42c39a920c5c6a542c198fe1de464042bf9b32224c6cd42bd91a6097c45c880701d901ae175806b05d9001639181d101e2001407742bb997a1eec65d42b9991a323c63f8c8118e629b463541c58ece28320b1c7b70f1104ce1798a3505dd04be0e288bc825b1ab43804127870a224c507412381e61692052cd49064e352a005c1270572048c097813717be04cc0058b73014a2dec0b181211719002e0b18121025a2e445d3800b17810ae60ba8c08824f306c60c82b9024e302a15cc13717b6060c0c9817b82ea301a09bc17b0572057c5d38137025a2e4a15ccbbd02be2e8c5cc8b9b17762ebc5288bac82bf04dc5c78b73027304945bb4137824a02945be412582be0ae415d813702720ad409242bb827a2d3215cc2ab16b50ad615a8a0b163a171c58d42b59636014c58e40079992001c66542b39a0e001468442af9b9e23ac6e642ad9c6212ec7194203840639742958e5a8407080c50b41619cfa047c73f41459d0a0024743412d814a2e040a282ab025a2d7a052c161055a04f405242ad85562d720bacbfd17fe05d450a414f99f633e40a782b714250aae5aa809f16ad0aa65d68baf0cfe19e407841e5941a1ab43d981e4854f16ac32042a3821603ba14fc6a30e0d0a6670a84731c2d09ee506814d04f50a5e50b89a3157e26a2113c22714190a463db8658818f282c32d80c7051f199c0784283845208ac11780ef06520a0c51041d583aa075c075428d936e23ec4d5428b893e) (ReplayFast.packedGroup 6 0x34640380d0891b05cc1fd446180a20f4c18143b38bde0b5201dc05908c200ec05a4379857e368a029c5c700a6282a091c03d02450d861d98a2085fb283c17e8a4506010d7e1b0835f18fe320463b8c6b14da31a21bbc8c91062230a066c643019a19020d4c1a906f106060d4837682bb05740c04423826e30fa1bcc42306f112262118dfc831f085c6cf8db6830f061c1ee818f1a65121e0c38d2e884b061c6964217842e10920d3cdbb034d10864f5854f14190e2650785390711070e4ed8a0d13ae070c21040c7811a031a1fdc0b907f508fe3ed823e887f11f421f42ad86b20ab2242c8cd117903f6505809b01f9120e4eb82e4890326f416d447f93b60b6a23bc3f707f203aa239c73305b111c60a081ee878b1ecc39d83c488db36e40d3446b8b6e16e417543a587a60e920d7c8cd035d0cfe19f837684e709cc509418582fa061411d81bd18390e2e1c582bf141d11a647488bc8437233445e4041941603f451d821a807700ec02081f488cf368c232c4251b6a085a231c1110cda282a230c05700ba07d202cc04f00b207d222fc645151e191a1c5cd990716366a22ecbaf175a044420a8a0a88b71e34556878a8697081410e8a1283470d2c0d144598862098e403826288af37cc6fb406d80da03ba02ac1f100aa07da13cc22b04f107ee0fd8a0c88ab20ec41f80ec88a708043c442b9991e0ae46348c7288a320f447482cc84130824505427593ae09d2227c33d107a0b32226c6cb0b56048a15bc831119a22e20f5c2b703d5112e1778a7105d91126252827e816f02dc05c80ea887f117423d8a1301de259421f444781aa22f2222c4231bf5097e12f88b9100e0802221c0f7149603e2220c71503750c9e0288210864b284c1938aa1064904c6098822b04dd10fe00180f0844b1fbc1984213941a0894523822082af084c0ab443b80a2282a21ac1350867095c0f8443191a622e2217c3bf06e9105e3dd826b082e0eda0f3c6c903cd10b607681cd0fde2014198442b8b5608020f4c5b703d110a63d98350807f054401f80f683a3276417341c9985e30c40e481d101dd0a3e332828e86eb0a8425282ea86cb0a6c1794341853a104a0ffca1713b207fa19fc33f06e9068e1a0833f0345085e19f821686b3050c1ac419587ba06520c0c3dd0301061e1ee818686bb0f741b241658252050c0b24137828604da003c12902860f74003415b82520f740a1815a829f04a40a183dd029e3592111c1290286088a0c2c143025206120bec143025205f20bac143025205d2090c143025204821abc00b06b905860b083568407058410142ab82c20aaa157c161055d0de61a0837886ef0d041bb41a7867e069a0d4c33f1b7e06a2212c3411bd5108e1a08dec8843284c0a98224883f08e464640c7941602642e180c685ff09f417f8a20883b00e412b8198883731fc1268c80861b283c04885390619106650b873b13b60b9a20bc73b14190ce650689d90d5a0ce220acbaf0cda2eb2208c73b04aa1ed4551878884fb0c441898a2081270244049827c881f201c46488b8881b022c11681f8824b14e4092440b8586354a1adc1611c1e04f41c28203055e04e608d82c7041e102a005c14306b6002c0de8c1c801704e40054341942a0fbc6f3414397a2050c5e9416186822852094c161007a04a2205ce7b02890ffe1658c0a87fb00ac253814103350386070832087f7012c1f3c02b05f10cee304833a87830f0446f8a0e864700bc17c40e181c20c8a0e9c9d703a504f670e8e1f040a380c704412581220f9a090c125024204f21facd5304e334a469e41bd985e06f4618410f84e2043c51141d3837e08d40e987ed0c0a03c21f9c0f301d504b66fb8e08816304b435680b087e3315462e43e7828207c21f2cc7f0efa32021f0cc2f0e3630c20e1c9d70a9e284a058c0b10e11042608480ec8227070c08943df9b22369a1eecce5054a339a1c7c04d071d049e09380ee87b7317463940d18b52048a067c0d1019e0ce21ecca0b0cca181416b41c5941a1ab430789e503890f163d083c4817b02f405f80ea87ab231c46a820c879f12bc01c82ea879b03b41d38122878b1b243ca43c3899a0bda1ddc6d70f110ede3c48aa30f1d0eae2d68122874f1b5436980ec82e305c407543a18b62067211fc23f141d057e3dd809f02bd0bc61768a7305e10e6e4ab895901e10a7e2ff829e872b13ac1ca4397837200d407f43958a760b62164c0bf005909b61f582c884cb09941368a208727050425b82a114fe104a1c7c02b017e05b417c4355805e0d520ccc4b70282066452e819a871b06d40dc80ee8713024419b4355854212dc175435384b609520cfc0350372067a016c02d02f20be206ac8cf0782283a069c0d301aa0c8a1a8c6d50f110d3e50a83e2869b37d470341a39bd237140d1434b9b3e36c21a4cd751b1d0d1e6ba8d88868b353c6b24007800e34e2159cd251a7106560ca82b28687321464c42bb98b231ba15acc5918e906160c28c4a82cb059461342ad981e309a111c165184106ae6078c2082ff056c1aa8da082b7056c1a98d8a82b7056c1a88d7682b7053c1a78d66829f053c1a68d50829f001c15d8d3a800f053c0ad817f000e33b20a7c14f1a4d056e0d5815b069632c20d5c1ab0692326a0d5c1ab068e321a0d5c1ab068a31c20d5c1ab0686316a0d5c185056a))) (q (ReplayFast.packedGroup 6 0x1cec4ed82c109690d8e1e78498859b23a4166417982f20d8a123c24b048e03ba20dce25055d00ee045803a87bb05bc1ee430783d60c1a1f2c1cd04490106505810500810ce6115833884f7118c70a412f91ca04ba0bbca0b02f205dc07582cf04f50d8e0bb80ea867304fc13742c9809a0b2210fc2db15920b620b3cc8902cd07f62128362819f133450a40c99aae0db2058ca0d1426276435681fd067202c406480ce828b0f9420d80048237284c36a83a7039a087a070cd350586142a067c32101c2033c07841178236051204cc117175d023604680988a4f368c0d343a581760e92292c3a701a1148e2438d408a4336940d34109874e042228fc2cf0749145e2fb851684d32ebc1348bac830734d46958d3d058613b20acc1590305147650a83e889cf1ccc3ce82d2870b04840d543639a820d766ab84ea865b36141a343299b26369a121c49b065a0ca2120c243048209f2002c005185d04e62448e0d040a38741c28138809702fc025418786c6061a0a5c14b030d05ee1b1835c8237046c0bd4159823605621b6c4e706d9146e2738d7e89d7139c6be4137826e13aa0b3cca302cd13a661d84e888770cf4474843b060912ce36a84b2889f0f4c2274395896a0e52105c8070755018e1058a1280bb017403141fb941a1ce430687b303f501f6042807c858f0b1c70b4115808a04540a8427b813a03da04bc089050102060608097010105b60b6827a8a07140c70a446392be385a1e7ca0b08c60f3a174c9df05d10ca619482788a3309e428041699b0a363204cca0b013205a218dc6050635145e4488318847708ec15a45158a1a0d221a1c7b30f1104665d781151759045e5d68117023106561a181948547385470b821d08fa11ec15140c7818e03c2289c26b01ed14462448e0c8a1f00f4320434389fa0d0a286cd211a6a0b0c15940b381661902285cd3d09d9141e650816680e3125c0384505987213a21b2c30f06c900160028c3089db354c27643298652126a281c0491c2d14060f98a5303e913f611d82ba89c334ac69e440b857611221facd5309da35e218ecd49063a352a1a2c40b09d907266178c310392042c27042fb805e066a0aecc9d02b9020604082fa837300d418a82ee82730abc09c411982322882012c1b9004a03fa05cc3f509d9012623d847d01dd00b602480b9005903462e080d0800f001c161834485670acc1a244fb8fb60892221c443141511ce50b89bd08e50ba63dc82e889f3026c07744f7939a0b92279c7ed04690ece39c83b289cb307427240b3816619121facd351a420b0c1fa44f1919a19021d9c60d0765139611184e489df0aac09c44e584760ffc0c2440b9a6a34ac69e840a89c723bc174433b8bde0cea270c71b0e4603c2124cc7f049232020b4c28f018e170c54d8168890b23a446140c3833a00f412680c30c890b1e4af89631445008e5d6845d004603ba107c2c7041d108e41388e9090906162708b73030904a627184e116e604a21adc4e506b50d16271834486db138c1b6421989c608620b2cb7302c9001e5b984e1000d056e27184e116e6108c0ad422396e6088a0becb7302f904865b981208477138411d435789c20d5a005c4e10016314c633411b89ca046a107c4e5041d13b62718d6889d7138462844e989c2313a273c4e31ad501be179814700de09e225eca130d46256410543cf813603e2061c3c105d5009e01780c3004d09ee01784bc82bf0ed41e7414f89c2138c5b98d35029d04e62728203027101c6506814d141a08ac13d815f044101b64db8091141d018e038806301dd016e02d802900d912e60a084b889cb13945098e6313ce3992272ce6308423992271cd5f10823582126c64515221922124c24d049203ba270cc4503b6311a20fca0d18d631dc20f41db8e7a076c50642ed806a0bb226fc279058913763db878c89b700d418a844a89b300d413f44d7888a383226ac03d05d513461df84d082e305cc0b841f984ee07e2224c343032900ce07780330891134e15082f289a300cc17a41a3868e068a0fcc27901de023c0fc40e78282103206ec0dd01ce0c92206c25708190cc607684550661089e440809f01ed05d613c822681cb2dcc0ba40d981b2039419244cf884a3502121c1ad048609f2261c13f03e505d60ba8121082a2e6a22fc7a10f190f7625782f6862f025404883168417082c55b8320838b28343df81c48047008c01482ee86c3191c322845f007a096c0cd433787520d8210bc79d05a505fe0ae8c891939050e19b8057060104a6211821702860f74094817f1b6d0576211815c832b108c0ca41678846059a1b1c42306c5052e211814a800f108c003414f8846053a260c8d3118512f6061804905f112ee50a83e287e3236c2db86408583285c41e82e68573323415c82c107e112e629c81f0896b0fbc50a44b38b8a0eaa21fce151c2e259c21f44b18e161c2402984cd060512ae3cb87a3144512a606a88c9079d128e04580e2893f08ac0fb449d83ee07cc12d80950c81123e39d848e840f06b4103449b845e08a45104499821a06b2020c09b0081125e506822b029a084a24ac30b14760c1a06bc6750cf60872025ca0b07a6012c17c80d702a1108e655825b195104de21181370926309209bc1371879124e6178c3114ca307221fce15087e385a248ca6703dd123e3d986d70f11) (q (ReplayFast.packedGroup 6 0x8da03fc08303da01fa07dcd7106920cb2014c411142d0086010802901f50ebe4238a1686771cfc19d423d941e022411e429b8a6e09641d7829a8157073450b4085812a021432240a9815602a40dd4437886e10f2238cd3505860daa21ec43d0605041e3db89df020d04e625f8138820f26142714031820e00c407142b9900e12ca082c1050945019615c83d300a20194108406b807212bc1da806a88d705c417b4457983a0b2c22b44698336141a231ca15074a2a12230c4e50575042625a810909ea0d0a22dc7990f4e288a17ec0530609049e17e812686d30da469a8d40835703940d54457984a1412223c8fb00950ce629c8338886b31dc646440b89ca102a219cc2f18621c7c3928a22885b0efc50780d5106222f21d2ca1509960e9210dc83104350ece1d98a16885709dc257801706ca03ba1eec0ed04c60f7218dc5f70635108650b87410095107e45d8ac11171105e3db808c827f04fc24f440f835a090218dc66511220c6a204c4af09b506d60258a1281ff12bc0da80fe85f7076c14486c905a6096c36b81d7095e09b40a082fa8563006c00e81ad0562131424a432382e60c8a1feca1507d10fc62e1871103750f961278003024d0f7622a821e879307340254221813e183c11043c7875a111a1bdc2a506f50ec60ed83b08767275c1908aab05cd0cb61968da48763142417341a38ad6068a092c1db0e660492199c0d70265068e1998150824b095c092414f829e068a0f9c53903e5042621089e7142501de03b810880ff01fc1f240b78f3a02da030c7a100c1087e47e821e874b0f7450a437b8a2e283a174c98505d10d6e41484fa868726ac50b407d83ae01f2197c82d0765049e0938d9886570eb41aa43218906285a18fc56b142901b629e89b900da10d2078c39b01e21fb419242f1806a0bc20d3c1a71b46369415f8d71068d0c7647d848286171e84059405f80be285a178c31505e10bf6086824e85bb0c2451e830a8213284c354810912360c8216ace191c9e13ba164c08903ae07c20b5c22b036a05aa163c1410a72124425c4287845a0a1a093cd9b0716049a148ca0b0b8a0a4215cc4cb08c10a6e2b2831e83e7023c0f94287811e07ba128c1db0e761ccc1438a0c82eb05d45064113942e20f40898ac70831092650a83e88487211c41882fc8483129426940419c9e0104244827508ae0d6a113c1ad030608960478500843f1f74112421585360bd20ecc22b045a090c195832f01dd005e2578015002e13620e8c83d0859070e0a48246833b09440fb41098d52042201dc25704f200ec09d826e8337317420f8c79057105e6150837a82ef0e9c1a14157942e20c416c415187620e9209cc4a105ed04ce1638e1481ef282c04e85128187021418e40b784b611c203aca170e760742030c25b0282066a02fc73b05cd01660ed87330a01012e50b89d70581011e12b83fc8083381409c8a12807f0fa450b803f096a20ac239403f87d2285c02384cb007e20c40258a0b00a2105c25a83eb07c60fb45408a1305a201641688a0d1416285c41880b701ee01044eb8133035a0a5c172813f0456076c12040598f422334266806106060c9c506831504f20c445098a171416105c0288831099609d44eb81c3052e14f40ed8059141a04fc0ec805f082501660d6805902ae0f2202cc53d119a282c1e7809b033a030c07c846b10ba016403a83c680bf02740bc805e81ef285c4eb8a0b1062103c464844f04be0c0c221821f052a07ac04f82c905a9012e211803f8d92091402583e307d21e84509845b141a132c50582dd142e275c252882b07a6105c0288047064e018418a84b507d60fb40bb8297059e030c01f815101ee03bc33f809f021a085201fc7a1141600fc1e782cf033a00042154177942e20ac50584b507d60fb417282cf10a2089a025c24507d2285c505841707a6014422183f113ae20ac26580bb049204fc2048a0d013a08ac25a83eb04da0a5c17281770096076c29e81f688130b4425a43f194260f8a1c6c26309810d8e09f805f08250c760a08432852b285c0e682948493282c0a88061036d06ce413848480c30924193405f80c2017c0d942f9860a092603283028387285c16c82e503b6070a0e0c3b503820e920c1c30f062a060a123c16f071a06ca120c53d04dd060e1238240814b13b40c1831d014a092422442dd83d61182164c85111010a2e0df84f301e109f613e828b05e500ee13c803b01dd0a564eb8296835f1e843c54113942e1cec23f410184de07cc04a83f0808f0fa450b882b054a132c23180470f420a7415084b507c6101c20484731426275c14b81db048a282c028826b020223340d784cd08760c5413c81f3012a190418c86450b620d8c0df4101941609ac02883ed052a0f4c167817701ee027413682f905ba0c9a023c46307d2285c41584cb0a16275c240829d14e60a5425a83ed080e100c20482e5052e076c19c826f045a09e40d6804702260b24505802d016e06dc075809d02010b2626581db04de09e40238339045a06b418389d7105608d442682c9010a07c412e846903b60ce411681ad045e0c141e583d109310b2607582c908d100ce11580328a17284c1f14033845a00ca1bbc8e906ed133619e83d311790dde13183768903285c399848084eb285c41582748933288424d825303e9118e1f48a17141a) (ReplayFast.packedGroup 6 0x7c412c809880ab0dbc7018df30652060424285271b0a363201bc4b5141e0014364882b078a28343d0878d0f760b4c0ed8a0b119a133450989d7142a11cc00fc4a5141605041f5818d031605c40f8813f00aa027404a8037003e07a406e80ee808334d469e837a800b28541f18005142a1cec0da4005942a32540da83e9141e00145058e2510622e643a1874106ee010202bc05705fd001650a83e3142a0fa40028a13142a283c10e4005942a0fa425a8a0f1056001446d8a1313ae0d0c4da89b1057e35bc62a8b85070231741ac813703360e14005818718d631cc60e8c0b035632542238369043238947018df3052e1d0c3a08d350966148c131837711860d6c5cd83a704e60b541b9834504f635e424283290a4e36146c640059ade31545c2838118ba0d6409b819b070a002c0c38c6b18e6307460581ab192a111c1b48219141e0afc69080af06de28545068a1313ae20ac2398e251c06129c6f9829703b61d0c0208b9b08461edc46680b91af20ca40c0800504b61e3436b8333004e046c13686a30dce02146188059032a08b46c2850d03720d1a002ca0f057e28340a08d6f1be631540fb8055046206e418d8485000a07242934085812a036404241c9832a1452020cd6f18aa2e141c08c5d06b204dc0cd83850016061c6358c73183a302c0d5844706d2086450782bf1a4202bc1b78d290586283411c8e03142628542538df304e603846bc8329030234d428683490a4e12140208e151c2e06e40c7847b12ca11740e4815a829f37cc62a8b85070231741ac813703360e14005818718d631cc60e8c0b0356111c1b482191a4202bc1b78d2901c235e4194818108da36140a742d591c6239c0e3845b0f5e1e32155c9b109ed053e7018df309ae0e0c506823918d6284c60e8b85181631540708d791b1a119c6fb8e09027a080c16a81591c2a385c03d896508f6259c15581c90552053c1a643ff812a120a1f0c96712ca1434154840a806b00d4123437b858613b20dcca0f119a140c21f837b03710e4e29c839282bb0b0c0644145973605740a28baf175a117433c8004843b0fbc1684133843a035c09985f711ae191215dce15087e10140f9c22d03e509ce506823918d631545c2819508920f8415d849f01460aa211dcd7908ad049e08c84c7024d05160a2844704760ffc0c24205840a09ca223c447028908f650783350479115e6c2835f1b1a0dc4249414598d231cc506817f028a05721c0c35908ad0b561c082d489a30c5426844c182c21112256ca15036a0fa4260434786920d1a1abcd8506ad128e1b783290302128a222c445022d0d1e1af8347030214842424165837a05921abc35f1b1a0cfc1ab84a386fa11b40b084d7022e38742224493867e11b4242c37d09ae058470e8159088b0abc03d412982b63694094418f9b46063a1a6c34d1c350e06222838086e3364c6d4435f9b220dc21abcd911b51002e005835e841f0d5c1af41619c9e0582101ce4f040501ee727820e80ef01ec03b448187d2124a1e1c4a3142d0ab62408a16836b0fa40da4185855a061214dc4ad05350cce36b83c2855b0394156416582ca141217ac21906dd091e25b82f4842b0c3c10a40d7866619dc06b40438086091a0b1c3a702c50a3e1478484898f2ebc33f8bac89870b0c159423b8476111a260c733142d070e0e180ee81ef282c16780f701d512e645686448967148c23240af9a520bba056c0af01590bbe21282ee8947073416841fd858607f2250ca1507d10d2e01c803d09e10b161aa826c815b02b4324417981d605c402340df8a7205e206dc0db01be0b120caca0d18d608e40ca40d781ae0d2c33e813288cb0b0c1ae4447847205fa07dc0fb08c90bd615082f486f30d0c48c8324836b12d41f181b486e734ac69a83451a7a35e42428d9306e6060415f8da685170fc414540138026003c22340fb86f203ea24fc2bb09fa11740024499941a13e40ba439782de12bc1cb4487942e210c20c436d851e0db222bc0e508ae302a225c22b098508961168224863311cc061414b983a052a177c487051f34d469e4241894a090422580d50a1d0376187829d05dd036614780dd01b20c620d7c743035d12563dd878c8927129c0a08413096a0f8c29e83211425124625380608907096c12b864081cb039428284e9092606aa18fc8fb063e285a0aec23b02fe057411c8482891306f427e441f84c6107a153c7a1054d120e63484fc848f131c1234385941a31ac11c8c7302cd0486090850509d2124c1c2414b89063094274845718160e12041c357029501de041807682cb120c0b244879ab213aa242cd590a350db66ac836c88d7355c28d4369890e0da2212c4871a850ad6212836882bb322c0ae4137826e3182005c137001506160c282b48577061415d42ad830a317a072c0e505590d66072835882430484156446988d62852223c26d14290f261e48a16827304e450a431d863a285a216c447142d03061da842c812f030404b407f80f201fa19dc83906750ec625a83b088ab23a422a88c2843f201441d821e82970d7c234814a890704841ac4435941a31ac11c8434890307b420c447f94260f8a239c53d0a520d0a20fc8d3083d025e19a809681ef282c1e980f688d712bc235443d812a1462085c10b0a0503de505805101ed0de61a48378865b00fc50742379052)))) (q (q (ReplayFast.packedGroup 6 0xbec71281f30542051c6d78df30a0613fc1ab4005800a2852020ca0d0e7628343d980b0806f04dc0054005800a0f8a011c4a5053a0c3c1794021896a01d2002c023000620ac5098a85096a0c844da89d7052e0fac0208a0b07da0b3c23983b1091638945c2835918aa04dc1c0819b0016007c690817b192a141c15a8085141a08e462e8c6b18e605fc694842506da0afc16180051ade0d741b783d30aca15a470184a5173637cc60e8391017200846bc82830652060402b8c95170a0e0462e8c7302fe02e46bc8e0314261b243d0845f0f7200dc1be8161022e01ec1578e1d09ae149c6c28d8c80af302c0a0805500b206ac13981f706fa0254286825b09e20d2426a85270806135c02440559c2a385c23c82990282076c252805505e20a0c2818059033a013c02b405587520cdc24d819c800b000c0118041142602145068a0b012e0012020c023057e380c5098b8506b2315409b83810336002c00f8d2102f6325428382b500062a145cd82c31be631746d78e251a6a133c0648081003e0b0c5c2835918aa04dc1c0819b001634840bd8c950a0e0ad40118d35099e03240018a85142638946d7882b13ae380c5cd8a0b1be6317460e8041141a31ac11c8c7302fe34a405c828f096a0ec40da82ab064210843a189b510ba026450682a10a72086c15b88cd1426275c25286c90f420a9c16a84950c820904076898309aa0c5418780d306ce04ac02a4099981610240d58273013214346bd8356810335bc1ae836f067e02bc11c80810e760cbc21483c8810331ac639817f017235e4251808100b902be50681fb0e7610a41e140819c2a0f8470b405588961262011c0231416283c0018041141a025c0024023803e32540018041141a08e462a8b8518d612945428b9b1b5e38941ac81370702066c2838d711a423174639817f015e002c0bd82b50432283c1508e03142637cc05c8d7906ae385470b80dd08fa11ec286802308150106542873b0f661e2436a86d3096a0ab200fc003003e285c5428a14803f007c1f18a14803f01040018a13142a2a1402a801f07460e641cf848b096a20c446d8a1513ae06d421083b108e61d0c1bb8263141600841ad8201074e03cc2d683ab04da014c040828105f203bc04a8483027d036612d87a1034100d618a8034816f16b440a835b04010216542873b01b20cbc36a82948093385470e82031c4a111200fca15141e0154020801f01e60ae4505809704d9007e0018a13142a01545428041016e037c1cf839907460e4446980491426285404289d70f761edc50581b50f0a1d0c10081cd03a21fbc192823f08f611f404a801f049902160428741036901260248453100a115206fc90b084103766b88df306ae385c4b3847d07ca0dbc19f805c81b31cec3d98788816f000c50a805500821b4c0f6804911d20e343a181b48093284c50a8a0f0a7202141cf839907460e444eb81b50e8608040e681d10fde0a94192814309160084024408583da12040da82a50e86074202ecdf306520d24236846709ae37dc1c1813d09810156469883d04be06d2022c6c904ce06bc20f40418976000c506873b142a2a143d987890daa1b4c50981e503da18340ff4021941601140108304803f015408a80ee802718141044003869e28540018a1707d1000e50a83e91c06284c5c2835918aa04dc1c0819b192a141c0418a15000637cc62e8c1d0026091460581ab008228540018013096a007c509883d084206d44748743071901066d784b500ea28346358c73088e0da422884231a42102417d8d711a52026410c80af1c4a038411d401f894e050429c840906560a841d6826d08260cd404480df00ba02dc02c82d280272e141ac8c55026e0e040cd8c950a0e020c62e8a150006004c36487a10f1a1ecc6358c73141a08e40bf8369010a06bc133841f1a4234a4212836d094a0b4c0ed8daf0f76282c7018a130a7237cc2048099107a010414780d101aa0ef41dc84cd003e389409c82f708ae13246bc849b1ae20d9c02c40d1828214e41628375032e0b22042ca1500060214505401397362e1462a8381192a317460e8c0b035605140098d7101a238945c2835918aa04dc1c0819b192a141c6058c1d035628540018a13096a01d41398d2b05de36bc04183690432380c6f9883d036a10843a182bd081202e40a78d790716140c22b40d1942a000c0428a0a80eb1cec3d9807506a21e2436981e2810b0fb40424013970a0d6462a81370702066c64a85070106317460e8c0b035605141b48a15000638940098a1313ae20ac15f8b9b1416380c6f984b50686215c0428daf058234d420c83b104be148c5068273081202e4286815d1a560a3c06840d7812e0fca068cd7b0946026608582ba810b0fac1d68005066a147a002c3eb02e2009c13640038006285c50a83e880070d3c002824500050156505811101f9000e0018a1507d100de06b83a10545000e50a8037094a00145098a0f10561b240d782670f421e343d783ef13ae0d0c4da82f7097e132471284731ade2e141ac8c55026e0e0464a80830336141c23882191a6a0f14506823918ba31ac639817f09661ee416981db14162e6c15f82cb183a050402a814103b60f1450688cd0d92000c185809510b201640f88279032e037406881d080ab04cc02a8d7901720d142db81df0202065404a822f0446) (q (ReplayFast.packedGroup 6 0xe6418f8a17009a044c216883d0842275c01a8a0f03b61d0c18e838d06ca136c29e822501de043405c843900e210da02cc00300b2000c02a821f0572147450b82010859016605280b711d212bc00180550a3a016450b804d05f620f4507831d078e14f4112842b03120bda02cc8e9095e000c02a851d142e0134216883d141e0c741e3836509b614f4175827900b20a4c0448468814b283428e8112805711fc052802b0005029600184b507d209b450b81d713ae20f41d983188057129c0a0825702e60fec1c7802b008e02fc50581a50d920f9c3db80a48013261400440e1907a285a063c83d063900be01780c681bb285c4ed805e80db285c036831c81b3285c425874305cd02f609a80bd01c5000e05b800281a7024412e853703e9034605b8a0d047231ac1618c1d18aa2e140c7812700ad032606480b8816f02dc50a83e88193282c3db802e818b105c50540b981e2015205bc4e7142d02d650a83e881630ff42738a16815f285420040a989c20b0c1fa40a580a6110203dc07b141d026636487b70515025e1f48a1480f706c40a8404187c6285200cca1711f6283402089d90e761b5400c4075835201ce288838300e601d408b400993a6002203bc511070601cc0ac807580f601d403b812d040a37ca027cd85009e01146c681a6811f239c1744013941619940094085851a2a4c0aa407180a601c2040c27903b20bb203bce1f083501d670e841a80e738940b0406f84320d7a027c4ed1af500ce2b5804e8047008c019406987c62852012c4c50049007e00f8a1680c30aac50b405d8306089c09d81f680b7285c4d789cf05c9015e6c2812880ab284c25d404982ca0e0200cca1311f6073c00c807703c5006650b804905cd005600c801480870524021404f942e1ccc10b404d942e275c47d89b710560d0a024cac705b501160b48370808704ec0b54035941a1cec0e2402f941623a41ec4025819e12f200ac0150085007e3a1884505cd000e25d8002800b023c12583870169000e001801f006a284c0018055142e011425a802f05a228340a089d7105611cc14b81db009e12dc00281f704f2009408f8a14806f2e140728245181500d650a8245072d00165098055142e05040018045096a007c01789d7052e20ac23982d1141a12dc0ed804f04b2009413c803500b2025412d8b8506b2315409b8435006e3254283818708e208e46358005057e0b0c7018d351be60e941228c0b01ca3174639817f0a46032402484b705420eb442b885d090602dc26a40499ade12cc1b780b91af20ca40c08d851b1a149c1a5839109ae0bac1c18403009100d60ed88db016e1272012c29d004a104a017c055003e000c022805b005e2832012c01d003611bc23a802507960f44510402f941e0eb401a84b70a7205041508413142a0e942658057053601340178323048e0e741898311061e050c18081c300e6099202dca1708220d4c0cc8a15005e015a022c01f0846015425b8141003e284c50782a10a72104c25a85390542285c25b89d708a220f4474841907620f1c506835500de2854022826c80ab118c001404f84520672022c0890a01007e00f8a1708c6000a012c0ef004a0d0200fc01f142900960d680ef00d20b72010c30710f9007e001801f141a0fb450583eb00b6000c0b784cb003e28340a084a5141609ac0288021008a009419e821b141e017441e82a10a72076c1e3836303e6103a012c003003e28345c2816f099600840228d21028212940cf8daf096a0924505826b00a20be40e18279192a026c1e7802500aa03e46b788cd009e14e41b0805910ba055a02dc16d01ed01160a084a502de067c2658a0b04d60144469844f04220be417082df05c6070c24880ff01360f3c07c864300b6205412184308043000c0b784cb094a282c1358051007e0114507840901a20a8429c83c106c6008441e84cc804300fc507853902de050426584a51416014410882f9035a09e4047828700b2064401040559ae200966358c551736302c0908c5d18e634d41ac8137086a0e142678465141a08e40bf8d291a7a00dc0bd82b502ba285425384cb1c4a06f4505826b00a20c1417c802503860e2c22e817d091206540528d7900a9017650a81b480ab37cc1b7833f1c06130c02e402181b20b4a00fc73b0492284c02584b48007000c50a8a1707d1000e00184ba800b20ac1904003800a000c010801f18aa2e141c08c5d06b204dc0cd8c950a0e0b0c690803702f634d41b584cf019234d469084cf142601845068075058632546358c73047205fc05c846b057e0dbc50a85650ad238945098061141a01d427f84b702820e641c888cd020e0bec474802305e206cc13c80810f6e385470b827b0546258c4b386670b86198c30580550daa02a43c6871d018a1e9c0874081810a35bc150853903f213540404085857e380c6f98d79065206041be8161022e01ec1578e1d09ae149c6c28d8c81030ffc280405593ae20ac14a81cd08e6015203aca0f0656015c50a4061896e0954247873b00c228540c9802f0ad6015c19d83c280af283c15083ad047a09b2010c0050846000c002801f1a422e141ac8c55006e04dc1c0819b02f60b0c69a836b18ba30745078d710432325412285071816133c0a084b7072606ac1ae8a131c0613fc0108a0d18d631cc22380b91af223a441e8a15078e) (ReplayFast.packedGroup 6 0x25c1358a1500aa131c0018baf175a19e41cd811908ba00ac0e584cb00a2070c187830705620c92031c097000602dc62a814b07b6044c635405f82262832024c097016e31540018b8500920f6c0898c6a80bb02dc62a8b85082a06141228c0a80b334d469081fc80af024415084d109bd014e6b88d8500dd013e05a84e7142d0136058842a808712b4098853d008500860108054809702dc62a8b8506b204da00cc019142d00260048a16808f049450b40438212285a01ec0c1142d00ee1d88a168073114450b4035889e285a019c743142d00c64188a16805723ec50b40279366285a012c741142d00860268002802f20ac4eb86c90f6e074c0df8099067a08dc11a820103d60a7c13084b0802712ac3cb80e9025d001e028809f013606b421d80208003001c009802714161edc1f48a17000202c40af806b076a0a9400b8257004a076c39d8a0d007614f4015810d04a209dc18b8a0f011a06fa015c00107d2285c012873b141a076c00383b5002e02c403580ef01cd00960008007076a005c058806b07d2009c5058013096a037416c8a0d0a7a0bec01d4001800e0fa450b802714160f8c5098001024a012c3db83bb12120edc0b1802480030f8c50983e9142e009c5058001141e182c06f8376804f001c0138a17015e15ac24681c0804f128400980330062009c250804d005500ce50689db00be12d2018c0691425009e0038a0f0346009c000860d0e7610a41e48a130975009e2738a0f000e095c0488a0d058d004e41e8a17016900061f48a170026009c3a0800111620a440f14001800e0fa450b80270e66095c39d8a0d0e861d040ed8013141600c4507800104a208ac09d826f0a7a00cc00384a9080d00ce04982a506ee057a000c031141e001c1f48a17004e1ccc12b873b141a1d0c3a081db0026282c3db88e906ee0a4416b8201095e0ed401c800104fe022c206811d017900c6013800707d2285c09240278026282c3db800711d20b5c31982d2804b03d4023826c8033076c39d849680270fa450b801303ca284c25d401380260e441f48a17000e02ec01c8019004a076c399840d14a60412012c0bb00720b4c12d8104803300ac0038013072202ec1f480190066095c0488031007212bc50b883d042a0a1413c813b04a207bc1ca4019800e004c1cf807d07d2283c0268a13091a11da009c01300d2284a009c013141a0fa450b883d000e123400c81db005609d4036807a8033285c4eb82c10969004e1f48a17107a037425a400b818e285a003c055016e000c257851d142e23ec4eb883d000e0134089842d084203641a18a0f141a076c29e83ad044a002c26583d300ca0c9c028826b062a070a005ca0b11d20e3400b836501de04340218055006a109a003c0190a3a285c0018055022610b450687410e860134507800707f20fdc00583dd01ae004a005c0b700aa000c28e804d141e001c1fb8113141a0fe421681db142e275c41e88fb05ca14f41d68019095e005c1b282790a0202240b880eb004e004a003c0030a3a044c5068055009a283c05b842d03b6285c4eb883d11f60b9429e822513660eb43a18741011e12bc0038079043e1fbc00b836508560de4192827900fd001e001851d0226283402a804d141e02dc21681db142e275c41e88fb05ca14f411283ad0e86006410083a70026001c1e9825b04ee10ac0d682fd0415001e02a851d142e000c21682011a6a02dc0898a0d047231545c28359026e0e040cd8c6b07b6059c0268d710032004c64a817f0966002c0c384710e860e9c70189d7107a23ec17289b30a7a283c1d6805b03b6023c1618c1d095e001c28e8a1701aa234c4668a0f00321b5400983d3115a0154047800311f6275c3c687af07aa0c940f5830300a6048c1ba40078f1a13745cd8007044a201c053801706ca10ac21e8482800f230c01288e30142021c05180cd0866093c15485ad0b560bd42308d2118161124138800702b63614054804f069203441ef8074804b1ebc02a808f107a275c00188fb1186238c0e3820d1306018c25e86f900b202e200cc48b00aa023c05b84c9098a033c001851d142e0134216801911f6275c41e8a0f03b61d043a1802505ca0a6c1d6853d1366089401a83d300e202e412780a30552020410083a700ba0154001851d009a35c405b8c55170a0d6409b8381033632542838083003208e40898c6b07b605fc1b48a17085a080469a84b305ea1d0c1d3883d13ae23ec17289b3141e0eb402d808f1c060b0c60e878d09ba1ebc5cd8461089213840548329012a00f446988c707aa3484286843300c6013c1a486f9035201dc2268056807b283c066803d0b5a0dd202ec25b0f32017421588d304c6082c461805311c60c2410681eb0649015e6058056812b22b405380cc8103015405b84c5019e000c00c804d141e10b40ed8a17107a275c47d82e50a7a08944d983ad05361d0c3a0808f099212bc03c821f0fde0d94215808106f20c9403fc25b0a020cc41198095097101c602a80b7098a033c0018019009a283c21681db142e20f44eb88fb05ca14f411283ad053613242578071142e000c02a842d0e861d0410f852507b901c61b2842b0102096c2808095016602b445680590fde0de403f40598e861d0410085a7079900d600180c50191004e50588e9002602dc257800300aa031402c856b0722))) (q (q (ReplayFast.packedGroup 4 0x7e0108d35058602dc62a804b041e005c690800300da10d40bd836b1ae200a4506823902ce016402980550016009c015805f00b631ac0208e031b5e004c5cd8073170a023c64a817f04e20fd4022846d123a06a4192806f0fda03ec159844908c20aa413489830979005e02f8055000600ac039801f00ca009422c40138026000450a4013804202dc01b8a0d142a12bc50787b700aa000c01580730072017c474800b00e20bec1e384090a7a08941b2804d01de09e412d810d0f1a0e9c3f78013029a10e4109822103ba00ba009c055000600ac03983251239002604b87b70d920fc450a80310512000400481e700661b6c0dd85c5015601840098983010a005c50b4073812e072a010c0970041010e04b80428033025c00c4071812e0362005c097001501be04b807280b7025c02d401f812e007a023c097008d00f604b803c8077025c01d406d812e044a035c09701b901a604b832080cb025c1604039812e00e201ac0970069018e04b83ae80bf025c070405d812e0782024c097006100ae04b802a804f025c0134025812e009201bc0970226000a014c049173602dc62a805d181600dc04b8b9b005231aa01bc03707b5017605b8c55170a03941ed809700aa000c01581cb18d6078400f848702ed012604b800300be012402e8a0b00c6) (ReplayFast.packedGroup 3 0x285401f841c8017000c0a9826b00ba076c24c81750032027402180ea800f28540da4005800a285400f4005942a000c005806300a200b4009803f141e0c341f68073002e06c401d8003094a134413c84cb04d6014425680570672034c1298007036e03bc002837f00360b3400e401b800610bc13e80cb0035007e00182a1065a107200ec0350885006e1eb8102800f01cc0034017803a006c03382068027000c20e400b80062854005803f0839002e1c480038006000450a4003800601540058021016e005c0368a0d008224740098a0b003e09ac0288a15099614f4015807300ca076c507832508120894183830f0385)) (q (ReplayFast.packedGroup 2 0x3c008848d02f200245054007942a0f8a002c003141e285402381b480030004506805d142a06d2000c00500022852002c003142a12940028a0b000e076c25688e9007200f4011801f01b60baa002c007142a09ac0028a1302a6017c00a800314260ac4016800b07ed00160018013141e0efc00240138006) (ReplayFast.packedGroup 1 0x280490006285400083ea8007283403584b4800328541f68003000a00040278049096a001c5098a150012075407580c30a7a01a2004c003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800024000000000000280040a4000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800024000000000000280040a4000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800024000000000000280040a4000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 74, 77, 79, 86, 99, 101, 154, 157, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800024000000000000280040a4000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc70881)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x103153) (leaf 0xb7d68236)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd619431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x10a177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc48831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842e821) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4d88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439853) (leaf 0x130830))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4581300)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x10d197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x123816)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842f85d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ce35c63847)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc59833) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722d459835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcdd94242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021f42e83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc658523e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5d64234)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d432855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a3144684d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f470881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8d6a236)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f637c6d89b)) (.fork (leaf 0x2022043c871) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120810)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x10ea1b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x102a03) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f80e)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121fb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10315d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4781f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e2d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43284d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xce19431823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10f1c5)) (.fork (leaf 0xd219431825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x109159) (leaf 0xc758723e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xb6d66234)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x108153) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x122894)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x10d1b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac4582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4d82302)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45788f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x110197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c470881)) (.fork (leaf 0x15a29451825) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744d895) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a23346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xce19431843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x101177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xce595242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6565234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x10a169) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021c437869) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120890)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c632c61883)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x112a23) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1111b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10f195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f88e)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x10e1a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5563234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd4da2246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238460881)) (.fork (leaf 0x15a2a452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x108177) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc758730c)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc78881)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0x11b806)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x820fc1e83b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b44af42e78e221c2a171c15d05c50b9676684751d9d0b8e24e846d0962133216fcf170a0e3c620afcf2702be3ca216ec6a713710b5e3a6874b02710b4e52286a70f390b263a3874302710b060ec826c85771e9c5a6879e85731c0c5a28704833f21240cf40fd81fa051215ac4511612114a0e2caa3038a0ad215bc1270289096e12d8aa0856b13cc27042b391961d1c30a85ba85632a7c1578b0b06910abe1a68a9e84ef0a7c13b42ad86020bec095425586120952155c8fb02322402154ca470f390a9e0aa87390d121a12152c281039a09ca14bc1bf04ed0a4642388fa8517240c5a98900850b2a8c5148a3b04cd09a65178a330741099e5518a2116c22872132c99d133e04e2130c98713122aba12cc90b04b1097e1bb83790255096e11688e704b3243c0a24255860a04aa129c6a3133e1a12128c70d16861c1a126c13b027a050a117ca39145e1382116caa111c6047c473422b86de0dac095422986e60dc4095422788021014111c8a512bd087e1a88357028508667a48f58831306246c342178312361210ac1891b05084e0c48d80842306246bf416382c63272107c163193508360b18c988417058c64b420982c632520b8c171191d07e60b88c8c83eb05c464541f382e232220f8c171190d05d60ba8c7083df05d463741ed82ea31b20f4c17518d5079e0ba8c6883cb002c63041e38306302a0edc1831811071e0c18c068383060c60241b181622fa20bec17d17b106b60be8bd682ff05fc5e5418582fe2f220b9cbbb030a05cc5d641ab830a2ea20d4ca931069068e54b858e833f2a5416f40939522024a023ca91008d067617f8498832f12fc0c9c69d0e1506360a685c5116616ea0c5cd991092366a0c4cd7b000235f20c0c1a90dcd00a654e832b00520cca0bdc6e5164a1b8a0bccbe117c602462e78091154105d6632815518cd05c664186a9190905be6398ae318e9059e64f86c71941058e64881591925043e6288c4f184a2b72059c10f1875002e0058c4b1876046c00581770306312c0598bfb1816307400581830162312c0598c4d186630d46128c19181206245fc411b981e2b6c60840b398762fc45688bf28017062c0598183181a05dc5ff818117de05f45ef811b02ce05bc0b8817502c6002c7ab8f5516dd002e0058b7c82c7058c5c5417582f22e520b8c175174505be0b88bb282cf059c5e1411b82f62f42059c18302ee02c40be817f1842308c6078c1118162fec5fe8bf117d62f645e5811b02e605bc5d58bad174e2e6c0598b9882372eec08d8bb48317060c0bb80b1186e30e46128187183a302c5fe818997d22f845658be2830f30946078ad7182106160c28b97028e2e620c2c16f1735060e6008157180505de058818117d902c60c1818502ee05cc0b78bbd177e2edc5d58bad174e2e6c0588b98830b05fc5e6418382fa2f6a0c0c18102fe05ec5e7418182fa2f720bfcbc500062f1a0becbd3029a2f520bdc16702ee2f020b3c17102ce2ec20b8c17502e22e820bac17902ea2e4a0bcc17902f63d547a98b6c82f7002c5bd417982c62e220bbc16702e62eba0b3c17102ce2e7a0b8c17502e22e420bac17502ee3d4c7a88b6a82ef002c5bc417582c62e1a0b9c16702de2e720b3c17102ce2e3a0b8c17102e63d447a78b6882e7002c5bb417182c62e120b7c167171a05bc0b88f4d1e962d920b8c00b16e505be0b18b8082cf059c0b78f4f1e9a2d9a0b7c00b16e9059e5c18163952a2dfa005ca9116e100260048b23001505860048b210015057e0048b1f001505760048b1d0015056e0048b130015001e0048b03001500160028abf000d05660028abd000d055e0028abb000d000e0028ab9000d00060008ab7000505560008ab5000505360008ab30005051e0008ab10005051654b8a931555050e54a8a91155104e65498a97154d04ae5488a95154904a64f8800a824f2174003412390b6001a090c857000d047e42a8006823b21440034119909e001a08bc84d000d045642580068227209c00141119046000a086c6bd000d042e35d8006820b1adc00341038d62001a080c6ad000d03fe303800681fb181400340fb8c06001a07cc5ff000d03ce2fe800681df17ec00340ed8bf2001a075c5f7000d03a62fa800681cf168c00340e58b3e001a069c59d000d033e2cd80068197166400340bb8b2e001a05cc595000d02de2b88002816b15b400140b38ace000a058c565000502be0038563000902b60038561000902ae003855f000902a6003855d0009029e003855b0009029600385590009028e001854f00010286001854b0001027e00485450015023e29c8008811314b400440778a4e002203ac525001101ce291800880e3132c004406f88260022035c409001101a617b800480cf0bd4002406585760002031c2b90001018615b800080bf0ad4000405d831a001202dc1890009014e0c38004809f02ec002404d81720012022c0b70009010605a8004807302c40024037815e001201ac0ad000900ce0558004805f02a4002402d80ee0002015c06b000900a60338004804f018c002402580c20012011c05b000900860028027000d007e0028025000d00760028023000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10fe688843999f610de675843599aa082666081f182ce32ba0f3cc550309059e1dd8167041207c463b8c5303cd059e0b38ca2877730f41d9cc13185105e65d3817884332e940bc41e38432078c1d98f3e83c7078c7a3421984320eec1d98f3c8777078c7a2415d82ba3bfc1dd8ef482bb057478443c387863bf41dd8ef28787057478343af875e3bec1dd8ef0875f05747824217842e0ef4742421786163a4a10ac215077a3a0a10ac30b1d21084e10983bd1cfd084e1858e8c841b0834109818b1b49084e1e08db2841b0efc6e0420b841608340c58da2841b0f046d8420b877e36fa0fac1f50416062c6d0420b878236ba0fac3bf1b7907ce0f981f50316367a0fac3c11b5907ce1df8dba831306240f983b51ad507ce0038d7883d3085c0f483b51ad107a60038d76838308540e083b51acd07060038d74835b084c0d683b51ac906b60038d72835706ac10680c718f607d20d5c167194d06160c2820b03e607a463c418582ce32920bcc1c1075e05e40d6818503560f0a219cef706963be2202c405153d070e0a6809d03850e9e0cc8186873b1c3c1ce4079829a020403c43978e260e9a05fc14d017e027403c4395829a0e5217ac147072d002600482f4856705341754297829a0aca129c281052d05560aa8252831b189c39a818c86330c6409a42f7933e0bda05ec157017910c62708aa2885f138c55143a187422a82216c00110511076002885e82c3058429d441b82ae182220cc8e9154110564728aa0857b000415e441391ce2a820adc15b13350e7e1cf8aa087470e8c55043a5874a2a82208c15b0829103e0ac86be881b053403c432b86562a72018c14700610be600282f880db000c036440b82aa1a12199c33315390cb61968a9c869f0d3c54f4345868a2a7a204ca1d1545101e50c8aa2879b288c55141ed943e2a8a0e3ca1b154505fe26e8aa2823705342dd40c783da031c62c810f189e314462d8663187630fc615817f181e037c60840c7879a071c61d811b079a031c0bf8c2d182607041d78179035a06141e181ab174a2b0c5d3411b984a30ac08d817e818f303c0638c10880706fc1fdc29b04f10c4e71f83271c810c36186831302550e465518a450e820e4206dc0db01ae04aa1fac7e70b9a18fa049c09101250fbe668871719a50f8e211812a87bf00242a141938e1e064a080c25102021c4c0a243c387862ee20e3c1c718850b7e16f8f1c87ab0b7c78d43cd838e31120bcc17917c90ebe1d78bf4840f080c572820686b337b41ac8dee8793348c3d98d24878f38fc4888e40836f1c840db8145078b00140a143b59ac20a8c6af43699a62348c6928afc865f0cbc54e434b897e2a7a0f2ca9d06662b0419741e184be13920efc2cf0a0a11320edc90d12122aba0d8c19904fe09d20c3c28704dd060e0f081df025505de353870282eb06641374171876a2444550416f86962a7a0b1c41f09461132084c1470ae502ce34f87ad0f4102c66f683691bdd002e0b783c502c605c40be8c8102ea076c0d8800b016205dc0c18c61189e318c6078187016630446288be30c5502ce5f48bfd0166303c627810917e102ce6058bf91812307c61980b3188d06c60d88c1903ca043c61741db83ca043c0ed8c331892002c63143c582ce32aa0b7ccbd19760f140b78cac878b05f463e81f9041e07be0b38ca882fb07bc1e281c7189205f40ed8c34878b317c0e38c43187631746288adf189d071e0be8c31185e061c0bfc173182905f60b981b1183505ce0e383c5078e05f40bf83c302e50f1e0bc8be6878b0ebc5fb43c3976a01645db40079ada001c6b743c19b4e00146d443bf9b6a0c546db43bd9cf6263473c43bb9dda129c77742df85be3c6427a8f1685bf0b7c55143b39e72058479d41e39e8200247a141db8362307c0f183af02ee2fea0d8c1db076605e40d843b3875e2fe21d8c6a70ffa1e92124cd23049234921d7cbf10bda2fca1d6cc4f18a219bc33481448753055c0a143a78afa1b9a1cec69d0e110c0e0008303058a0af21cdc5c70f050e5e30685770ae50e5645c85c30b75040638181010e0d0e465518a1916b628820cec4b703390e3e54f821f02860144158438d8cba0512033ca9d066600a422a844d00ce016c0a141d583aa069414d826c8387070c03c4389894a108422640cd819203340954387886e10d40954315862a2a7a1c2c21f06590df64718aa086eb13c420f84e4856f241415b88fa86cf08d40a14365924a24a40a2420584022b1c1024363892e2c3c248405980b22a7a1b0c42509210d763388673155d0d6e19886a7148a09944dc42df9e2e3c6416f8a3115410c9e48f8919028903a619382bb01d203ac31c434986922a7a17ac98f05e90d3666b8cec8473348c11c8d24868f241459988fe868723ac550433793d20c920e2c41f03890cc640385e50e8e0b4a194c5bd05650c9e07d80f90c710bd640682f4864b123c58a849285e312dc1784197897a065a0aecf0102ba3c0a191caf904dd0ade07782b686433b3476789d313aa051218ec98b05150c6e403880b02610c66567813086233844713430b9d0e056c74442fb9e460bea180c41f09b90b8626282e082bf057c79642fb82be3caa17bc6c10d460a9a17aca6714f90bce1388af704d90bc620b848e85df26ec5b189be85db2a7c25b834a85d7182c2dd42e98c36)) (q (ReplayFast.packedGroup 6 0x196c1c64269859e09a20a0ca9d059e128c195405383fe014c101413f827e0504556406980d2050a283c80109910c0655184f10601105625181de86872a841a18414886710cc28344878aa6121a109c5550aa6084a1d7c433075d0c2e2a9830a88bf086422f42118a3a0842003c2190a3a05e40038de283eb14740fa43bb843205e41dd8d4284171474105446f8a3a11ba0d5c219035505f610c817c818f086406341ad82f2147410c81ad1c5d111e0bc82190a3a111a21fc21902f210fa175c21902f20baa0c5c179043214740c58e0882cf05e410c81668ae305e410c83bb1a7907c610c817903e1079e10c817903cd043e10c8179021d082610c817904123462232c00b08c90f0e21983c282bb10cc0ae445d886611721dec433077912362aa848c8917155424542158aa6085210bc5531cce085a2b7c5551d3d15b62aa8ea08ad7184c30b81388ad306940d3812a82231cf439f87fd0d4e044409c84c3016a05da2b3c35308222ab21bec96f06f9159669182471a49158e550808d0a0a0e7a2b0c5e311fd157e52286a70f4915766288663189d0a6614c827481d7243c075890086ab0a6c0618272836f05e410c81b707de0d321a9c35306aa2ab22adcdd9153e37ec6fe855986b237842abcdc31b9915466fb8df906b2370c22244638f3e2d243ce400b8432118c2ab8cbf0366154400545578356002a0d9c1b31959155674a84251d2d0866639816d18e905e60bc85850431154e7358e6907d515460be80c68a9f18842f2811a8a47030c14f85228a9b047c08a8902823b04744e0403b80aa00ea2a5c11f022a241201dc03b00610df62e6837c86872cbc1a142b38bca0aca2a4c1a1053e0bca1f5c54907d62a722a4c9811541151e03483b90285047608e89b889cb139c27245458332150e25284908a831c3c34d870c8a7f17ac3d4435f86be050a03dc09900f514f638781448a773b5c76c82e51d723b020c2cd230f7a34920b9c4ad09fe0582087c173021e061229ccdf70a6f37346f041b399a206cc669415b82b62aba29ac69d1382042c3854533921e178448045319d5a3b02297c087047a081a296c1ef041d032e0bb86a7019514ae67c8d008a53348c3e08d2486cb38fc1b28e408a4f03fc07c84128a4b07240e5812a8a470a1c0c782708a43385c70f451d9b120b446c5451b920a03bc47d40cb81961c2a28bc7ab0a2d132e3d684ca8a2f1ec455745159c6e3932289c8f1082501ee03d840c8a1f12dc24c42db85b60af2160c29b0581142e7628ed682e305c40a1450787860ef40af845b03de0bec10745038f5e051227ec6c10d8a04e227acd011a2d13a62e2811a89c709b45748272821b1a6c3d687a48207043408187a489c3066426fc4a506c5137655181cd09b713dc0bf44d58b9a1fc431d44d38342123a149c1a1097a123a13ec27d052609ca267c6a70bd6293c3ce44cd8fd2131a265c69f0f4913263f284c78d861f82262c34b0925130e36786cd027113060ca812a897f172432d863e87c710841f143b38766278a25cc2c705790d86251836082272a744b883eb15410446088811313710b461688a9c833b128c20b819c892b128c17f8494896b3aa475e42139d3639bc10944619c8a396222cce1b1c69115e70d8e2e889337cc7044447800e3772222cdc91bb90ed66e48de2842308441da44439a5234f2220cd291a8510fe1048d12887333f4689443799fa34620f8c1f119d910d66588cc882cf059c66143c19962330a1dfc1f308b2396a0f9c1f308ae391a0f9c1ad089238c20d6c1ad088e38720d6c18b088a382a0c5c18b078237d20c5c007077e377a003c18b035a07cc0038d908317062c6e541ad886a06b42218d54886b0eec2208d3e87770bac21f8d2a85d7082421c8d148413082421b8cfe841307c421a8cee83e306dc1048cd8836f059c0f88cc482cf079c0b38cb2836b1c740da81b6829b23142e0814d0e76179c1754329829a176c19443b3932a20fa16fca730b2506f626281bc8097131402540958a3a0252127c537049d05ce0b98460830b05cc61f81850776315a0f3c17303ce0ecc620415d82ba0b7a22ec15d08b90f0e1e1845c89633b2476e449f9d963b6a24bcec91db512367518eb689173a8c75a44879cca085a242ce3d1ca511fe71d8e5288f338f472844779c76394223ace111c5111ce6f48dfe88e337ac700446f841a37520c4cd49031111b66a5818888d7348469a44699a3e34d2233cd211a6d119667a8d088017002c67244638016338a230cc3f03cd05ce2308173182d11866098c2c83c73cc40f1420f9e5e078a0fccf311e6907be7978f34818f031c66641ab818e332a005c0c70016333a0bec1ab1969031e23081ef041e07e4063817d18fd11860d58cb888bf06ac65b41e39e66078a0afcf2502bd0b7e78a82de88bb3c4c16f43d59e220f5222dcf0f07a90576775815c87873ba40ae43bd9dca0f0a1d7cee1075d085e73b8216842b39d410a430b9ce60c2c1de8e8086170c2c74744599c86115e71684499c32111e70384459be20f066ed83bf8316371a106cd970419082e6ca820a83eb364c0fa43b59b1e07ca0c5c007076a0efc6c6818b1b390efe1e08daa876b0efc6dc41899aba06220f4cd5903d107066ab81c08423354c0d64007888608440038d51076a358a003c0071ae1110e69d84419a4e) (ReplayFast.packedGroup 6 0x95e5518a2f1152102212ac4bd064908de5518a6d117a101a119cd3106d20f24295407380ea01cc22941ff8a0a07fa111c4ef02c1068e40386a70f5105be76a8ea50969056e7668ecf13aa136a058cded1bde02c41af4035806a2a720aac70d0e1601641a5834480930a8c1544045808a2a8201ac03500b22a7c11b84d1002e004412f88c106e22a8402f806300ca0004251849900d60d2c0aa8a271456012408387090d4d05560328063046e2a7c251806b006a01640ce849906960e741b888c102aa1c4c38486a682ab2a844b7825904b60d0c2e481450242045417786a6820f1c4438a8260819f29b439b8506812b021c0834035806a134402f80650946023c0b1409384b217442f1828a811f016c22a406b8d8e0d8a024c96f13fe095c30c895e806b005c032801504aa2a7c01a821f00c2018c0b7805f0912079411b806500c6018454f8035043e05bc24486c705da0abc1118233080a0d2c26884d9002e004412f88c106e22a8402f8001002a25bc17485db065e0ccc2c2806b04ae033c00187130176011c024804b012a0fdc04983f3011e068c50880cb0546056c2e185cd027207fc0b68154834725bc4af85b30c2a09cc09c82a30729033e550896f1486033c34e8193165611540d189d505be27044338a0d10ca258a1cac6a30e15095e4b789ff140a058c4af816d0c2a055409c415b8b4218e406f815a84670d2c02f806304ae122436381e506e22a8400b801104be230411b8405148625bc1748233073a136402f8063065e16141ca87130e121a9a1cac5d1019e03ac2e489ff0c7216cc0ad4257802e019400a825484670a8c0bb4223953e005c032801504aa290c202834b046e005c008825f11820dc4550806300ca1b4c244896f0c32088c4b089ff141a02d41ce80cf014a08cc353415b8fee09ca067caa104b617242e840458b06096a01aca9f09a2017c0328163094611540228a05006a019400a801704aa1b1c0b68155000204e41b88aa1052d01160ce823700ca018c2518015002e095436384d109b2004412f88c106e2000401a85dd0d4e011430a813902da0552022caa112de01144b78a4309320d2c3638157141a29845338233138204744ea89cb13a214f40a2870b0b1615f405d80cf04ae10143fd81db02b501161118553072a170c289403586e22a8400b801104be25bc0ce8a4300ca018c2518499069608dc00a82550d8e055c26884d9118218642ba8577006a283412b840512c202d411986a6806b18644b78591044e02d401a80450065095e0ab803500661a9c151870b023a14f2022c2a302ed00d6061825709aa00d4022812e8aeb16342ba45e58b1a15d22eec0010591176e255819906c508ce24c82330696047429e8708846f018c0328293153d08c611b82311559176654f834f158a05ba2ebc68d0f5a1c3c20745d585461ff415243e587e20f9225fc6a5081512362468b25097d174e332866b064115b66a787f71a99031e2b680c70a1e331a063c0c719bd143e6688cd315e632fa26dcecd07ce3b3a1e8c3cb07ba0f44556442b953a128c162832a86472a8c11484da846710ac287403b833600ea0e2c1c51545046e2e1811a817b050c119808b008a010401a80bc84e30c8c13845d184b2051442289048b9f0f6455645ad850203441374575900e05da246c5c90cb61902245cd2304863492235c26f15b209d2233c46b08ce348c6928d1b15fa3432079c63d01e618ea1e6c281039a09e20e3caa3038e2d341e64217842e12320fac217091507060e081f4835706ac66f456d818e3382246c56d09190efe2b68eb286170c2c7228e5e841b084c28e817904320efa105c20b0a3a08346eb45738416374a2b7c20b1ba10c2e185856e842b398c10a40e181c216b20c0c58503010ac6158857481830a0429282728077030401d42f58b1a0bd21f3c4830ae505ce1f3817283530b440d4443588be10d214bc5c30bd20a5a099c09b0265172e151829b08c5170652183cc825f04d456c812e8b7f28bc0f6427b896612ec13d45bd870e0af22ddc61b0b731ff43a084cc84ab09542dbc4a3092116d6730821484f70a0c13d8aac8b67037406f82228b6312e409545af9152291c48045ad81c604aa214c11d0289109e2138429025516ae20083ca8b530384206422392de088a2cfc0d501b204aa243c4870915080e2cf83c7154104de0998ac5026d00d601780350405169e72485a58ade397418545a385fe2a72020c041009e080a022c039008a080a2d0c63f164a190229ec7130a79167e71f83b91c8116766288149189d118623082128b371e8c5a087a08b2f18542e0872f0b2d0df668683c91a2e34b21b3ca2f06f908ce11983668b331c3c34d870a855317a43a382a88b2f22fc2f4811a8613069c0068309007a00c22cac03d06550da669983691a1a345a018c12b019a00c22c9c1850a5205122c8c8b112de256a17ac6c505e90cb654e832f160a0cb22a9c2650aa50e1654e84a3070915ce240814313a615ca1f2c3e51559163e089895e8b0f15b475843a5960a0e922c1c5c90289125625e84948b0304b4569812e8aff0bfc54f457b93862d0c4de45798fce173431d457586920abc1a5884913710e1654e82ff070915ce001814480cf2a741678066885b211c216428d851a07fa2aac0510691154e5218a24806704c4019812c871b))) (q (q (ReplayFast.packedGroup 6 0x8520c2c1850759031606285aa83bb15cc6f240bf83ba02fa310c69b0f5a19d21b3c5c90c4109d60cc836715b209d233cc72b0a061e0a1fdc27f07f5083e353811c82bf057c10746778d3a26ea1fdc59f07f519d63d38b350219197e02c87088bef0bf42d545f5821e0f0221bcde5053337ec2fd418f831e0a621bec33b0be908f66e1823c80db0144036430999f2340421b837c849338e4726423d876a148c6ec8444842333e417584430be2084211dc23d04760d4a022c0ab014a011211fcd231a4a092411f41b5836a3342176c011001e0c22105c2ed041506260c4820a88df0bb423741ef831211ba0afc15f03dd11d62fb84748c4b17dc71245fb8bee388a0d5c1ab0bf5031e06385fa83d3351c0f445f999ba17e21a7c34f153d157632f8aa2823722ac08d44eb89d62a8a2a7c55d1539049e0ec8126819f1894067447d9166153a1fbc1cf07ed06060b6818088f711ec23e824c8a5b14b4767413180a2053c098467389e605fa2b8ce4d1c5638da16ac2d50579070e04281c289d317a4274407d812e01f2108c571042119c623e847b028518d631a8ecc8cd7272c7674463949e1ff423146658ffa1cac3f046639a5a1102011c023004e0c621ddce2b1c6507061dd81c08cc30164096465f89e208a421746578c2a186409c45e1953e087c0a182d5055d09d613f81cd04e9106e2f0841a89c706fc27145619d9e0c844d185608c43243c20c460d869a10da2fec0ab0c1913661de83af09b1054e1de81528a73293c2f5880708c71a9c23145239bf217f21eac3c91a59042602c810885f714e431041f983ce148c61241e398a2053c627415382ba0ebc0af83d503f20bec0f14151989e05440a943a99d9a3b3c190848309020ea2327c5ed025d115624084548c77161431d43e79b8a2a7454f8dd906b2184a069c0d30c75061e4ea83e6819b03340c3464d9bc219221bec37d047234b2325cd4503d1171666d85f8836b06d4669454f8b8a153a324cdf70bf9191e1e0834c83a307440e9812a8a9f1cbc2a742f986a20be231cc92902b518d62018ece8c5b0d34681462b869a10e2314c3d505f5189e6e78de08c4737dc310c5fd1c3d15462a885fc8bdf032c2144005848e00142c9437d9a0634341be8d170bdd187e71985a68c3b35040e04535869a340c68b407d80fa10320a9c153155901be0378aac8a1714e42fe444989e605ac2578427089910a629a84288867125c2c3850b0865100e24084830285088e14783f104450ba606182810805062e174818b0892185e1ac8dc287bb0f740b044eb8a1a13ac2184613888a1122306c0a504b2178418e460b96821c1a301c8450c05039e073863884db0a6c06e826c8c1315dc07946078e86102e350840a8c0b064c0a2858b0201180e4e989ba8c0321141a345ff8e1e1a343734561921e15821f9c69d13aa0fca160c0dd058115f6389857d0dc110764e9841c8bbb32fc2ee40d381a618fa2f3c1cf0e8209fc13745399bb22a7c54e8dc506b214e208dc5e9023517760b385dc89b305741ea84d88bbb0fbc1a645519bb22a7c6e78de10aa10ace2e182b2848f348c1238d2486570cac31f45cf845a149c0a244e58a1a13922b6c2e9089102ee05d86388a5b272c4e88aae8a3b274c0a244e7989e1674013814289b3057c17d852c82df3ae4760816e88b7116c17d420d92de229410642199546139c286843084271424226420d8c22262c4b041f38bba13642e7820c82f3177426c85cf0ada084c28e8179043207cc72c41b78b9e13640db44338bce10ca224c5dd0891001e2e784d90ada001a1ddc4d90b9e0eea23ac5dd08e90c462ee8310835b177426c85cf0ada06b2174c4d90b9e0ba221fc4d90b9e10fa175c4d90b9e0baa0b3c4d902cd15c626c85cf0ae107c626c85cf03e1043e26c810e869b173c1a642098b9e136410444658b9e1192005c5cf001633d4685415f8bce057a17dc5e705f517f62ee8e0c8bf7173c67945f98b9e33c22fbc5dd1c1d10be551842f15f605fa2fac33d063117ce19c83328a071eb4281432b87d60caa0c5c5cf0bba13646ec818a8be308e468645ef9a5e33e421c423f847e2ab2220c441038107fe0b281fe8b7f2a8c45885be8bcf3c7c5288f208bbb380c4608e0486d334741b444c3898620043f04247848e090c0a145cf99ce073c674406b884a01aa1b6caa306da0c02228c45515ca11422cac087040d160e2c38ec48aeb1614195455d87d216522a9c29b0a0f167c13944c187d2141a0b1c2cf02c5066e0cd84c08887110c1084385953a050c01f83848a570b3c2788454869f0bfc1a98aad09660d3a289c2cf0665141e01f833482470f8c2b48490822f045c091857a89c70a6c06e84e2824f0a6c0cc8287018609e208cc119024e15ea277c8450af6049c1a344db91fe2d7447e41e783ce136660780df1821048608a81210af513462b78de4899f04fc18c423d843e08f41a941e783ce043c2ae8c3a8927107c27044898946107c24c446d8332111e255849287ef1fdc3e4846a87e726fc5a989c0872b201c267436784fe07340ba432585a20b3c1924027804e00ac1974023804a008c197435f879e173a1a1c1c11a5a3502192c367154107062b681c0841b15b410642118ada08420f4c56d03d10bb62b6846c831315b40c442e98ada111a0c5c56d03150b7e0e6828108d5) (ReplayFast.packedGroup 6 0x16a62498cac84a734e40f780c307720a6c129454f833232b21e2c05505d90ee6686800b08d2119c1e48cf91a090bae2fe8600804b00940a1420585d61a2a0e1c36f038502ee58a820507c502160098084817302e405d428d82ae18d2102ca9d059e153a0e8c34b0ce1003600a800d03a20a320ebc59d03c60f141d6409980ba081203fc07f01320dbc0eb85a8873f0ee41cf46b3954608a426e45bd8bd6262c47d43198f7a150434d80590f3e17b42f581348057030c2a44025804a00ac18c4523918e2a8a222c5231bb21112062c3db018914a60ed85bc816f14a42b2815a816b0c5414980b7016a2a742518499069605da2a3c139000215a2224c015058a1122159c74705650c9e19380030a8d07e606381ab02fa117c65f81f91959126e17f81a109351ac61f184de8af3186c2bc46af84ca2a8a128c0b7016a0942153c6a1054d1ab66ec8a9f043a11cc30b856e80f3149403c40958276025234eccbf07de1a622f8c04d0c9517761198d1b05d23432293c22d0a4e14f2238c019003e02f221cc5dd087105c62f88170843b11c46ec8de48437086c10e812c8783079c1e0421388320b441094699998e1712343c96f0c2a1a72322c10f1876184215ec3050579131e3fe84c688db0d2c236442b953a0f6c215402980522a7231ecd1b1a6118a60f180048baf1a6c2eb45a592de17343224191897a0bfc0c8455b85fe11b227cc8a50c7a2a82134c26915450ebe6ec85731bca11c42ad83110bf638dc2428487092e39342da85871d8a3b5c1de815d02be18a41d78ed31d823ab42d28e4909f238ca31ec8bd11821372155c5eb13160aaa29fc1450a06178c3d44521878e148216ac7ff0a7d0afe15f82d48837172420d44f99b9a13e22bac387084a08da27cc11d1c3d09ae06a826b01b20f8a135ca9d04d60bfc54f449b894612f424d43b7954213e41db839e87d70ccc1f5863c865715d4195463d865e16140f2863c84d709ac2db8a9c8837196c487841a88ab02b405480af149e180207fc8a9115a03fa166c2cd08a9095617f825481db1e94076879c8ce3128c33844d784560f4c26b46778e26162438443df8b161c4c128429d853a12ec1ef447b93aa19da07ec5eb149e03f2144c47b027d0586144816086270c4c00181708b83293c343440d9546060c180409780fe025c206458f87a6163a26bc0dd0b55101e0e784d684d3290c2e08b4b080d00b6041802d07d209a2339c42509c1135e26b84068cab174c25f4141953a0c1c0a045758b0a190a296c5050a5903fe3398aa281df03fc077879e8a332a7417f8574835706ac66880c702fa32b45788cd283731c5c0dc41bb8e2e06ea1fdca530a31090e25389dc808f161402341f185fa1a620e9c1bf07f50286050824280e307c4038408583a602121eec60f07b913a645584e886cf0d9c5504045815a0112266c37309990ffe15183fe82e305c471f45c18b822a8a326c8450af505ae0b584af03bd00a625180288c8f128c24c45ff8946048a1aac355154517ce2a581448be30564189448f8ad2123a2deca4312090c0e54e84a30932048c16285f306050e263fb87e904e50b1e28282c70711036e20080da82e33904101817088171a8420586d50e1514b604582008a270b1c22745118b7a04aa266c083017d10fe54e84a30a2505ee3638490821732fc65683ef0c8d0416085810502f50f563f885fe874b0d2c2444185887e0614221434595461cc4522826685b32a7c25b82d9068905e60d6846102f20f1c70b41c184b22412038c1c10c3901be038806e8523392c2d240fd93160a42069c0d301f900ee186803a871305ac1c441539d723abc760816f1db2054a1d1caa1074a0e8a026cd011a3a08ca017c02f025e013401c83a2805f00bc01b83a287570b3c1d540db8256036c02a80328383079c22f8cc70b8a340c10483d503810f5e1eb80c4897f14b4766444d884a107c204428d81020a32042c00d045202142064441931619321ffc5ed0caa04b20a0ca9d07a605021aac741080d08de5518a43046d0d3652285df0f510c2614081bf06a907060f3845f198e17141e0834d061233e417581c10be211021c8c56905d109062d183ff048211342128390889b12f454e84a309310f7640084cc851f128414783dc851b05ac14643ff883e0a4a047c08f0899090e13284be83fb05a412181fc87bf0ffc28883de8d570aac28146a9862211da34ec5c30b411a661ed825f018908ee1a88357047500ee01d812a848329b4551841f0d3108ee120823a8d331a7434c46a5848e110a34ec4bd09a51a6617f8a9c8c03096430081448d2f016c0fe4241848a09040a146959dbe0ef2223c5eb04b2211452789068323064422344a982d2050a111c4a904451a4e21a83ef0b891a4606186908cd719ac766469183420a7c1e64671883e12620a8cd2d03d1001e0038648829f3144627814f0b3a19c40a844378ade10da2dfcaa314da16fa347cdfb08e91a2e22183c9042110fe108843f0792110a343c6a70196040e3ce81030f491a162f187a08d07291435382d30abe032c081c0ed020506d6294856503691a0627981cd02fd19362f58900823b2a7c6ec83590c99040e4e0811d0206051233fc3170842124233ec27f0a4a11aa33dc003048d0f7628083dc8ceb1424517842e8c431ff4395862082a3054462842159c92)) (q (ReplayFast.packedGroup 6 0x7e14c83dd003e132c1238342836b32fc0da44cd984a0f042718cac800f001c71941e98d1e15d41ac8556830b33e461283c10c5606120b3ccf9184a19e46808d0d1a2e32fc0b3402199f2309433c8d011a2e0a9c063804d02a207a40108438889f054426681e8836b32b41f7844e81c7069c07182f282cf059c0da463988d23a94719847f0a5a161c71f8e41040618e2314c29504e5059e0b3834300430084314452d8b6a3a9423c85a703ea05720b7ceb91d4a38ac1e3846902dd10f6766815b087a08d42964185830a02a434445c586e20dcc2b4417183c600840b84461888619ec34543bf842a15e20b7c457090e169c23084b11d5a05bc2e2417584fe05d20aecea51d5a0efc29d83bd08b605740af468b88861a242c982ab187505e60f181788d1333e4221862904091a1671584691c6611fc2c341b59a1a345c1a181b509ad19e6153869c8cdf2a8c52388a903d913061ab84c08be3116c0af4559896215641e18ecd1d9e057c24185f108b518ee10a81f50af1111e23c85a7090e3ab42588ec11db218ea1fcc4ed02c109de4c588a5088d079e0618276836706cc0f340fd917603f21e8c3f907a119b634281448ccf115c18543ab89e20eaa323c4f100cd17c618985f083f3191c0fc465588f209242c346478d222a8a0d9c1b30d3118ee11b863a8c8b38cc2d48622886711dc28a8487086518ee31d815e8ab312c42ac463b877a08220aec15d0c4b12c424f82e51d7117c62d383bd1d5a14ea2a7cead0a9d161e24385b50af3125c2c1855987863b5c0af83bd08b50c2e724830a896b12d476a43bf877e3b1a24fc587093d153e2c38ec688ff38e472744699c6e11fa233ce371c9d1196232846885670acc233400b8016119a1e1cf0b07851176785845c88b73c2c22d42379e1a0f0a104cf0d08b506de20f8236814706dc10440a181460282262c6c7098913fe2f88a9e836f079c0db43ff949e0ffa257c31108f10cd62578334894325bc2bc43ed8caa199c2ac43cd894213fc1f68160869b140c1a640b18a9e0f32010cc510cde313a00fc021003e02c2265c019003602c21ffc4cb07fe02ca219c5b51e1a10ca12bcaa31486095a222c4451c3d131e66384c68997293c26545fb8a0617ea30ece17053117ee1cd81448bf319241e645f183ba0f7222fc84908bd17766e6856e8ba718b4306456f877215ba21bc359086d150e20f854287432a8416784f1074103de1358d3881eb03d407b8206804b00cc01245598ba60c8433684be87bb0a642ac83dc800f001c70f4221880a0882242c23906850cd61678334847b047411e4237884a08da0cacdcf1bb215446f08e1f079a38e424281f5078e3932007c013001e06543584225899233e4026405780b2015a110c221044a04b22e2c53b09b116ee6e783b48b730a8c13942dd948a0b7202ec05d0d2d01f606a81cb00f916a654e8359153d02c60588a9e8aeb153c1e2457387de17d4315456f87ba153e6ec8de08a9b2a74251843f065a044c31d432f953a128c19741c5953a0d440e245338696126213cc19904fe09e20e9c19903a50cbe54e835105960cba20bc417096e0bfc323451d82da13c40b1450f937611ec28e41e783ce17142fc850f078113a6299860489af18341a18317099b08e422444c78b8a06cc087405780ae1c0a23ac7d30fb21e72238c64b0d59117e12c84da889f0f0431542c186ee15a416044499a1a18aa21ac7fd0f390be616582f88857114c583844e80d314ac0478068821f043c2e285f90a1e17d2203c0bf0d39042e232810a87bb37f42fd43cd9bfa18921e2cdfd08e908762b9821c877315cc6f343918ade08720f4cd2f03d10c5e697861c835706ac68242fd8356341a005c1ab0015031e0638d048567031c00541b7836e340a0f3c1e708690a9e0f3845e821f043c21a4287894e0d2c24c425385fa135a119ca6d0b7508be36082a6818b0bf406241c3862e10aa0c8c01d08e102863a180a081af035c0e1418f91720aca008c011089106262128406824f1cbc274410b88ce17c40c440cf816a371205fc10f08bd02d60c8818f02fa031c00583dd0322063c0be80c7153e0f143958127050e042c3ff86910d3a1b0c1298d0708de08cc2ee8d0d034a07c42f5898b016a020426680bf154223044b785cd079a0f7c28181a2816b033c4c585eb0b2e1b0c3ff81cd0fca1cac2ba839109f20c8c0008aa112de173410680b502721a243508397077208ba085c287024e063c0be80c71876043c34982531a0e11bc1b48d030d22042a1eeccf91a0a119c237804d0d26043c61d83dd018e33e468284c700990f765518a6d0e820f72264cd0d079218f2263c6910d390f3655083b98a9a242c20c422f8e56140c33c87a914a208ba0d1c5eb149e068a143c191154607e653681ef8fca1cac263861a824f06443958127154629b43fe861b0991049e0c8818f02fa031c0f7810f18761cac093839483df1a4c129846f0466049c68641c5859607920c8c18f02fa031c69c81ef06120ee20c7c1f908be031c005818f038a2a7c0c88cac838b1a74683846708de08cc68681c514da16ea0e2c26b154632b40cc83cd04420712129c00b1a0e119a119cd071a3608ca0c7c1f908be031c0058cad1a7207bc1dc84671a0e1a740df8287031d07e62a781f9153e16a4551864514da16e20fcc1f904a5) (ReplayFast.packedGroup 6 0x3b7c69c848d153a107415380c70cf2042c026864b0d5a0c446ec88070d4e290c75c83ef1d4a340465f8a9d1b8a0d6425184d103160a641ef85ef064211b432a8cad1c3e0f0426b850a803f2a7c18780391542063c40385eb0d4e2a74251818b003e10741d2890f0b92196c16e82b90e16179442382c90272181c20586d70c8619442d7401f8072201c54f830f1542063c54e84a303160f7c70a8c25054e33e40638679009a0acc6e2846f1bb20d642398311078e3ae41f78ea51a0232fc76f896f046618442468d3902060c843258cad09a20f0400f84d708f2142c70f824903ea15e410a8e2b1c6500e65218aa111522a7c01c841f00e628344ce8a01142a1a9c03b80df01ba036406a85b30b46046c2c8826509fa24b454e804509460e942ff8677006a0b1416d850f08a101de3538c25054e33e40638679009a0acc1f78cbf153e01cc3398cad07823404306844f04163b7c01c8a01141a2a8445483c71d7238547528a9d1b8a0bfc25183a506c20e4403581a5034e0c444b78233052e011469c82651bb2135c30c867709fe142c113832108f2387c12481f5092e01dc33c8d01197e32b41e08d3909ae0a9c063804d0c1a113c6ec84ff0a16387c1248a9d05fe19c425984bb06b23b7c0e6841f09e63ae4752825f03c20f2c1ec83cf04f608fc2868e2b1a1a38cc0da82150b0637646e28c3b1d723a9422183e708ae0c2c75681531d8214ec0f984d918a2313c2ce8ed30cd2056a03bce551c560eba039c0390d4e290c54f8a9d00e6036406a814880e73ae45508cf9184a19e468082331a720fbc65f803904ea32b41e084d71c2a0a9c063804d0c96042c10e83111d4a30ec0718d0d030a1a9c6e783c70ade154470f824907ce116410a858314862a7c54e82ff074a26e442489c1083e3b7c2db81a7029201cc72a816e80e70bfc20f85b7034a128c0e684f30802097c0f084e3079601f413d840300e601dc17c84a88293107c17f83a50bfe26e401a82c505b5038e70a8c25054e33e40638679009a08cc69c864b021634041f78cbf007209d465683c109ae08741888aa1083e13cc61d8a43078e3ae47528a9f153a371417f84a3074a17746e68167040a08f470f824907ce116410a858302920bfc14d81cd083e100406e81d501c6097c13983cb09ca09c20a4ce551542385476f816e82670524099416798a2313c2ce81e30cd2059c228842b059612a20b3c59d07e6061c32683ac807300e454e415d8c2a0992079c4a5033209fc123800f09be11ac21081cb0b3e0c34179818b0469026e18b81670369007e69c84ff003e135c68b84cd1a1900e60798e551c2a30941538cf9018e19e41198d39021601343258aa100721ab41888dd91a020fbc65f8a9f0ce632b41e084d709fe3b7c75c809b1c3e142a079caa1052e00e41328dd9184a0a9c67c80c70cf201341198d390c9634041f78cbf153e19cc65683c109ae077470a84ff02161ab418882ff094601ac353842509320d2c33b8edf1876290c45483c71d723a94079829b1a1a06142a881951c3e09240ae40f388f234e4550896f18763854752820101ba15dc30c8ea5037e0e2407983211c5614540fa8579042a38cc70f850a840334340c28551032a387c124815d9c56158471983be80732a8414b82330d4e25bc2518a9f05fe290c01c818b04022a7c17f84a315420a5c0c5815d1caa33e461286791a0200e46868d171c2a0a9c06382331a72042c026864b0d5a0c446ec8c3b1d720fbc65f8199195a06d40c283170aa213fc70f8edf1c5618e2100c33705ba211c10080d901aa0f8c2db420185e60a8c2e080cb07ee10a20c5c4fd098a05d642382dc82bb2a841e386a71bb2385461282a719f2031c33c804d046634e43258d010072343468b80dd153e0bfc100823502ea06d418b84ff197e30ec1f78cad030a154470f824902161ab41888ea503ba0654521840109c63ae476f8e2b1c6608540ae8579061618d422b859d0aca062a11ac2a3039e097419b85c084032a7c52186a70802138c06e8cf9184a19e468080391a1a345c70a82a7018e08cc69c810b009a192c35683111bb22a841ac8c3b078e3ae41f78ea5197e0bcc0cc8cad036a061418b855109fe077470f819504923b7c7158e33042a05742bc830b0c6a115c2ce85650ad900e601c8e5515423b7c70a8c25054e33e40638679046634e4085804d0c961ab418883c71bb234041f78cbf036232b41e084d709fe11e461d8eb91d4a026c70f8551040a16740f186350b0e38ac28a409b9c5618e201ccedf19f2309433c8d01046634e41f78cbf036232b41e084d7053606fc3538a9f05fe290c70a840101ba09b427186c70072026c70f850a8137385461282a719f2031c33c810b009a192c356831115420f1c6ec8d0107de32fc1e084d709fe11e475c8ea5049218ec7158e3280730e247668635075208d404d81330072132c2be8397050e05b421d820087ef0fdc164857701d1138e17f84e2883b0bfc20e44e380a20d5c15844cb8d4e1c4c06587090546198220ec41f100e1a9c52284a3074a05ec1afc5e504ca17ba13dc30f0946126425984bb01ba09c4314835e84e30c3c25183cf04f61262081c8070d4e291418784a5001e066413f8673066e19fc15c80e10b16179c1388102822f211408b841c848f003c270842103a506c60df829b0361)))) (q (q (q (ReplayFast.packedGroup 6 0x9c7198e1f1c42385c1f3829708c203cc6564023987630941538cf9018e19e402682b31b8a11bc03b8009000e2a741198d390c960e441f784a3059e2a7c17f83591a02343468b86a7148a395475c8ea5197e05ac20a817b0a66114465681b502da05943018185062e373c1da83b90aea19240588edf06c612640d384bb1c5611a424380231c6611fc2da85830962009c0e6822906ea01d41fd851f0096376406d8003072e032c02387f705460cb4139833901aa144206dcd0d1d4a30942c980db1d5a14ec76084d91da612d40bc83a881b730942d3829102e206b2048c6190c2a035c039c1750271009e01382030a59008e1f38e20801333e461286791a0232fc00484210846036c01183ef09ae34e411940238012108421181bf00461fdc3f4855280472a7c00381bf004601dc3088009162a2a7417f8091184a0a9c67c80c70cf201341598dc508de0fbc6808cbf0842108c06d860d089e0e446e683b90aea3b7c20f8e551d723a9428580b11c5601ca06dcc250782074c6564091953a0b3c7668ecf087a120c4e989d5014a00e2004c0770046184454f800707de06fc72a8eb90a0a3a9467c8c250cf2340415380c7009a0acc65f8a9d1b8a0bfc0b584a308de32b429983c10c1a113c06d87f70fd22c943fa819102e634e403384d702260f8452180091dbe126425d84b30462081c04883990726190470b8e3f07da38ac1d740db800e2a740b58a9f05fe128c0bd82cf01c6267406d40e3800e2a740b5841502da2a7c17f84a302f60e5c16784510a0a023c29980230c22290c1f98039017b0464090811680732a740a2838d02ae087c1f540279d4a16d42c184870b0e1564055815a8047008c06a80d907c62a7c13581b1117a290c00381bf0a0a2a7417f82cf09461054299808f08a205ec0b681650b3e000435380db0fee1fbc3fa819102e6019c1f08499097612cc118820707160b6c15f847b05de009c4e589d104c20ada013c003072e1fdc05e402380462c54210841f184a0a9c67c80c70cf201341598a9f000e01dc1f78d01197e06fc14d8279195a0f04306844f041638ac72a8eb91d4a2a746e282ff059e0e441198d3905e6376426b856903ba37342858edf013a07a403f8137004e00e2070c6c30d8e0bca011ca9f000e0a6c0df838904f222f454e82ff059e128c20a817b0a6605b41cb86a701b6211c01140db8d4e290c2828a9d09461054228853302da180c050839701b614f40a2870b13aa1e3420740db82ae0ca403381390226186430440d78c320572011c451148611ec28782ef056e055c202802301b501de00380ff153e01dc06b8421084603841198b15084a1a9c522830f117a038c54f800701ae108421180e108020c3c0d3822b07960f4c54e40e3866e0bcc16e820f0546211c07182a904de062c3fb86830bde0b242f180ef0aee0a2c49980e881ff2a8c0e6836c81f30e340a280f90c8103b607782f50a7a094206bca9f000e035a071c6a7055229140e7852501da051c29e82650e160b7442384fc81b7100c28282b5059a12a206bc0dd061e2a741e985ab06d60dbc2b485b680ef2a7c0038077084a0c3c52188bd01b613bc4c588bd1486108406b80e307c615a436181b71002051c19b860505ae211c28d40db8842108c54e8a43059e2c5418783d30666109428280d70536038c1f180db036e051c10f82d702d2211c22584830af501de54f800700ed038e0df80d70ad209b205bc1330262050a03fc0b100e501de0df830f0a0a2a740a082cf09460f4c20a845102f6019c0b2815700fe06443fb8181148614f442289d30af60d840d3822b060501ce23485870d0a148428a4039851a10f2003c0071539007e35388070572162c22a85990c0a024c328848c800f2a7c550801f1546001c20f81cd01fe293c17f84a302f6201c1ef82ff074a064c2fe8600800f001c54e4021861e0de41bb848e800f001c0ce8a9e800f2a7400f8aa3083e13cc5278aa1078e07340bf8e2b1d720fbc61d8e151d4a2a7c67c8c250cf2340415380c7009a0acc65f835905fe0e9401c8d0d0d4e345c010820b00e634e413a8cad036a061418b8dcf043a15bc1888edf0b6e06940d3825f1caa10cc05b8eb919f230940c28dcf0ade145421985b51d9a3b3c2c1860313aa111c1d6800680e700e4353801f1546107c54f82ff094605ec1d28aa112de073407f84f3149e05fc135861b0ffa064c02b80cb012610142db81a5034e098c12f812d0bda11d421a811112b500e6550801f078e2a8c20f84f3039a05fc7158eb907de38547528cf9184a19e468082a7018e013465f80391a7209d43258cad0782135c0398e5500ee160c2da85151bb213fa03bcedf0d4e3a9400f8e2b15420f1c70a8c25054e33e40638679009a00e469c864b021634041f78cbf154609d465683c109ae0874188847709e6107c0e6817f00e639542438a9f05fe0e945278eb9187612c411b815f04120ef476b853b1d9a3b3c756860313aa169c1d68e330422387c6e7811c80e70de41604039803e2a8c20f8a9f05fe128c0bd83a5039a2a8407f84f3149e10c413586a70ffa064c02b80cb0442024a00fca9f003e067454e401f8072007c4ce8a43154222a4403818f04ca13f42f2858d07be26bc2a08259068d007e01c8aa1078e385454f8cf9184a063c00f8e55041a25bc1198611062a) (ReplayFast.packedGroup 6 0x2a7455181d9015a107c10c88a5094603fc17f848906c612ec259826301c61b0c135813f027a029405483df0e26040409b870b0b1217b404e86a3031a151a09ec0e30d86064c12c8141063a1e6c09e414184c62a7417f84a304d604dc1be809d0ad20b140f2413d8ca60ae2056c3f1095a0fe2050caa3083e2a7425180e300661b0c3fe8aa101fe05dc06580590b320284452853908c6293c05685ed153e0d8c1318581080a174207fc57f0a65039e45285fc815f0934057403f827a00fa057c03f028500ce551841f006501b607f80e6807f00fc1ab806c80670604057402985fe030c1f48aa3059e10fc2448029067600ca057c0e3197e2a8c54f8a9d0bb632b40be869d05fa371405a83591bb211cc1e483ef05fe2a841e38e151a723954251848902f60d2c52786a71c561aa40a08c3b018617d41848111054a343432582a30b9602bc06585e3031e0c8475281b08283293c45288071316050427441b1833a06c2019c2ff154613c4167841f09460d8c24481a7034a08a42068301097209741a08033011e17820c7ce150bba14dc70a84670c8903962fa80e482b71cc44c3818f04c1043608682810b7102be69c81d281571c4c33b85890c15029e05780ab014e201c0ad41d3868607341d3817083231fec17340b9892602e4270418183022a8a051c6a70e62201c0d1898b0572162c05141878e62201c0d1898b07be028a0c0c2df039a069c0d2832282e3101c65f8cad07de17d429a41518b6a03ae243812081a738cc06940e383f200aa069c467032102de75c832106ca02da05cc425068901fe26884ff0a6e01fc2d440b78a2a061a051ca470f1e1aaa00fc01f154203cc069401f954222944b785cd153a073454f82ff0172293c27984a3083e0e9420b85b702f606940718a9d153e0bfc20f85b7034a128c0bd83a509e6073400f85d7032627543fe81d508a1007e550896f114a2a7454f82ff01720e940e984a3083e05ec527801f18760a6c11c8ea5197e309465683c10cf204cc1f781110b9a002c0b8816903ae028c6e2815108de02da071c6a701c618842eb819313aa0a8c2288453058a07dc28340e39542096c12c87650eea10640c082d108a102de7158a9d05fe107c2db81a5034e105c75c84a3039a2a84452896f078e173470a825b02e228bc51b867503ee05a412f86ad1caa1aa40f0826b0c3612841fa80e30b0a03ac19780b683c322946ec8e2b12de0f1c69c8273090a037c27f85a10a2a03ac0a4898907d902e654e8a9f05fe1fc4550896f0b9a128c353841f074a05ec05c41d5858a114c0fb855283a706642a141b7845e01ca0daca9d084a0d8413286c7094614cc2f241b39d9a3b3c19084830365064610a819080ff0454243862300fe04820d9ca9d05fe055c2e3821f0a9906c675c8148835f107c2db41ad84fe06642354195884a12620c8c1f50243160c24f8120830f125c0c340d395422a8c517834501a609920c3c1190b6a061c0af40f392de03ca090c11f024217c20c7c5170ff6157a0c3c18708b5062e1f780e4830f160c08f400b8266002a0aec1ab001504ce09982fc826304c417e40e58ba61214224831680eb145403a83c702b902de20280b6817302e40728708830b146c2f941818c0619b20bcc427055a08a42d840f38c3203ca0bac3f3017a05120b9c5bb088903ae07585d082e32a8412d82590425034e550896f0b9a22cc209822d0fe2173439780d30d1a1eb43c140d392de1854069868682df0b9475c853082cf0e74595819281c72a842e6825904b610640b38a4f01c5059e2e6838d028a18fc3b4841a82bb385c311415b8a06051434d87a8829316d410b8497023a05240af41159c5604520a9c5d3089d05262c1811f0411026e052809a828302a4057827682670a9c0d986788263101c05f84c6825b3b6434a41219dae117208fced70d29047676f823682333b7c1e141178d1e11a208ac3c508d1044e3478476822318b41b44103884a1242004c2a3035e0022050c72b0141008e011838481d3293c074406780ce2a8a042c1a50ad2167c04240e78b6e069c2ae40e581ca039a07fc1a50b6d03e65518a2f0e6219ba079c57709a903be17980d90cf903b655180d7068901ce1328072813702b4398809a81d31cac3d6869f05a9038e08f8115068d036e39b87e70c1e053426140b18bc61ebc2cd40a1949e1a9c3fe853e81371a9c403834c80ff01d42da40778966127424c4075877611fa024c4fd00920382033c41f085d012e45e8a470881001e0038a9d153e068412a4047850605ca01cc1a104a9009e20f849a80472a7425182ff05960d44199400980b21c32003ca9f000e067454e4007800e2a7c0048aa3083e13741b983710ad22a7417f85b6801300243538a450046201c0138425117a0e5427780fd088203b416440278012008c40386110662001c54e84a3059e2a7c17f86a7148a141420a817b0a66023c0b685e50196064c050835b04ca10a409c884302ae177c01c806705762c9408980f8804700241198d3919f2309433c8d011a1a345c61d809b00ee00240038a9d0046109420f8edf153e0bfc1198e2b06b230941538cf9018e19e402682b31b8a11bc69c864b07223764268868f117a30ec1f784a3059e29146868e551d723a9465f8dcd0a1602c403f84691d9a3b3c24189d50902139c18984390a2a)) (q (ReplayFast.packedGroup 6 0xe6c07d8025065500c60058a9d05fe10945068293003e13741b983710ad216da012c65712a2251442381850859002e55188bd0072007c54e807304d2109425182ff032a12ec192845100ee011c036806b029e002c61d814d0369002e0128aa3117a00e400f8a9d094609a421281df02da05ac3f88397184a32fc65683ef1a7201c46128025154622f401c8cbf0266007c54e8269084a05ac65683c10cf20fbc088800b1a72192c105821d1caa1fc475280d7082e3ae41ac8dd91b8a06cc018407395461cc45518039153a0bfc0398539014501ce0128aa30072007c521807304ce1dd404b807b03320b1c077407b9546290c61d807304ce1dd404b807b00fe108c210859f01c101fe55188bd05ee290c03982670efe1e043bc825714c22a74192841709460bfc1cb809d004a2a8c5218c3b00e6099c3bf8779117a00e41cb807b0842108c6128cbf026632b41e0867907de04440058d390c96082c3ba8d2504ae385c1428ea500da39545308a67003e141454e8325082e3ae425183ed011e34340b88dd90d5a0d0c6e2807e813b0cac32b8951128a211c216857b0a960614082812903520ecc121409785460a6c2af408f804a167c5518a43053606fc2a982f303ee15a4225809d026e19a41ae89e502e901ee6128025154622f401c8cbf026632b41e0867907de04440058d390c96082c521807304ce1dfc3c0877904ae385c752806d1caa007c54e804714c2299c2828325082e3ae42518e2b05fe12640bd807701fe077c228808f09760e5c0a781f703d60fcc0ba8071062602c410e86a91bb20a6c24384ff04e6145406f85b506560fb40904073954622f401c801f153a0c9420b84a3084a27ec4cf806b0ce603fc0ef845102da1fc41cb8a430d4e165c03986030aee0f542fd406d954600e400f8a9d082e128c17f83d301ba17dc1b5836f024615a40a38103066e165c0db402580da2a7416784a315461cdc3f38a4305fe09ac45e850514da09a40f68425133e26740ca87810eea023c2b583b101b60a6c2a68351067a0cec012406d95461cdc52185bf154100e601c8a9c80cf047c0b7812c808732fc05040298c4e05cc30b8622804300a454f830f00422a8c021802900422a8c20f81a7034a097c0414043835e2a72010c029153e019c0d381a5004207c454e40218e622a7c0148021080201b407185d7061e034436381a7034a010c5508257050226842cc839d05461ff402c827304360ffa033c0e305ee1cc454f8029080201b43878a4f0d4e0c3c068833705e20ba405983ff0bd2016403986c50e110086036870f0f5a00a454f80d1100e14e4074807b03462a8c0e6872f083e09f40338021032e03f427e406d953e00a40368aa3061e025c0d78a9c812f01b45518029034e069420f825f01071a04551406d953e00a4187808300da06bc54e406d953e00a418780830e6201b412b8361153901b60148a9f01060c3c55083d706de01b2041ca9f0052069c0d28a9d03e200a454f830f034a069c0218aa10e62095c4ce80f9117a293c517844d01c61b1c17b84a3128e255c2998093024e02ac09c407b948e1cc42f580a6805b34e41a1802d02e101d640083df02ce0baa033caa3053a0c3c0ec80d100ce107c27284ed00ee0f44556406d953a02ec2db404384560f5a014c029001e29b40f740358e2e00fa007ca9d00da003c54f802901c6290c02187310162015406186a714860bfc16783cd0946105c20f8489074a13042db817b096612ec0d2822900ea00d416d8341067e14ac144850f0636032a03ac41f0b6e069411484a309e20b3c06183e90306048c041809700d20eaa021c00f00da2a7454f82ff083e16dc0d381a50452122425181d907d2010c064807b0c8d010e20f8029153a15a404d400f953a2a7c20b8eb900da0bfc25182cf0982038c01487310792003c1ac8cbf195a05f41f7869905fa0fa469c80cf1caa376423983091a1a13241ca864b1876010c0b883431bb238ac7528dc50a3214dc01885f90c6a045403a8203090e16d42c186250232057c22d812d0a62169c71986231c2e28bc07c80ed14c2299c3f883ed0b4900c626885370061028e45e818701461b1c19b4043879205c41a18dd903b900c671585f900ea04540a8402d86123432007c199153a12ac021806d07d200a454f82ff06c6156c05c800f066a1084066833d005a00c204dc4a305fe0b1401a833903c900d601a82c5057901b603680e3100e2a8423e80290e6222c45178a9d09462a7c17f8417148a1a9c04d844d02f603fc1af406d861234e407183ef1876101c65f813115422a7c0368cad0bea04443258029153a105c5218eb909463a941e382ff116228bc70a80cf1caa34341e487310d4e05c46ec86ad089a0d0c0ee83dd01fe05ec2578191014a2a8454e802901c62a7c06184a305fe290c4588a2f0e6211340bd80ff01621a9c0e682a5021a0a8c065855f0e1617443d887730b9e25b408340a581f20d145308a671c5614542da80eb1d9a3b3c33589d11346056c294406d805228bc05c4033852e01ca014ca9d006600a454f82ff00da14e202ac05505d901b6551841f00d900a654e8a9f006600a2050ccad0ae500ce01980a11546076420f8219153a128c056826b153e0bfc1b1848904c612cc25d80a5100204fc09b837d013a15a416281e4814b2a840508033153e) (ReplayFast.packedGroup 6 0x30c037829505420054292804080df02141794041800e2a841f4800b0502141416780410ac500560038a9d060a2a84161801507d202341e6843f0176128c2b183b700de1142045c0070a02058203fcaa101160e7a006c00d00fd025e00680ac8127003404b8aa2805700340154091801a03aa047c00d0241022600680b6809700340254085801a029a03ac00d014901c60068aa1115a0dfa031c00d038d018600680a080b7003404d4059801a01c2026c00d011d01260068084807300342044035801a07b2018c1cf037e1e72017caa11c2a177404c401f803e2a82014c98b149e009c0494011953e376400840278cba0122008ca9d1b8a10da007c69d02fa06b4656400d953e2a7420f84a305fe126454f84b71d72016c0488cf9153a2a7c0068027197e06ac251841f05fe05ec1d28a4f1a7237640188aa1114a0f1c7158e151d4a39542498cad02fa1a7402680290c961aa400786a7153a001c06185d501961c2c01a83a8801f003c28a84ff017e30ec155880700c100360088eb900b6024467c803115422a7c1208cbf0356057436183ef153a0bfc25180070446107c6ec88a5078e38ac70a8ea51caa293c35387fd007230ec203804d001a2a7c54e82ff074900360c980cb0e16015c0498717080a00fc00283a900ea12cc25d8363001a32b401785f504161ab42e986a9090e125c02c811f0b0616d428a84ff00c6062c0e68d0d01ee022203aca9f153a0bfc251841f093100e60e8803880232a7c20b8a9c801b001c0488011001a066a01cc8a50d8601d2018ca9f000e023427981cd083e00c405181a700720dcc18685b7153902a6202855480a337646f683490c260144352409d953a128c0e240679d4a153c312806700b102661e3857080d338ac0344095843e08ec2ca4079878e12ba00fce15003d01a60898117078e1872032c03b1ca900c6140803080c7198c1f7862a80c3039c302405f8192005403c4059816202a408c400f801e0522024c80700d100ce1408032808b10940594031801600c201cc1cd001e05fa014c04d021611c2000c06300ca00041498a9e80032a7c1bb80af00c601942a286a7000e0c241bb8001017a012400386a706d62a8405e806308020ddc0308065017200a404a809900722a84056810700f500e60aa8a9d0386128c07885330cbe0c6a014c007051e1a9c1b58aa1017a018c200896f0612343469c8377015a017c0308065000202e402c8045001633e465f81ab195a05f434e804d0c96042c353800705023a9455083c7015a385471586330fde18dc3fa822d082614f44848155100e00944048c3b039e076c25f80390086102408d89e5043a1abc38480ab0d52031c2c98dd91d72110c27f802900fd016604e80b906d62a8405e8063080225bc0228007051e1a9c1bb80ad00be0184032857700b201ec387853d0e26096c4228455121618bc47f81c30bda03c409789430211027604e84090d5e17a408d85c30b3618c42938059800e1b840aa84a7050e1144384805900ee126418d84bb0511031e02c82d8817f32b401c40b18162057a05ec0d1000d02e61bd852281670d2c24c40218ad216b2005c021001502c622d800f041102be1198aa28113003c04440ad948e2a8a054c00f023901260248aa28097012c55140a784662a8a052c1891545028e007832281430b4c551409d85922a8a04dc99d154502665138aa2812b28ac551408f94162a8a042c7471545007e3118e2b078e187a007c00f153e12f454e82ff0466152406a80d9070e134a007c23309e6001c02d800f0502073420f8a47153a128c00f8085142a030c2ea806b011e2a7c17f81c50d4e03fc2f7870b02ae1c5c0574085800e030c119800700b6003c20f8a9d09462a7c17f817b038a0734279801f117a0a0404a8a470baa09bc04c824d0d4e0b4c07f84990bda1c2c02b809b025e0214202807b154102661ca8095800e0c2411940918042002a047ca9d033a2a7a044c4eb099d020e65680391876184203fce2b078e034a03dc7130e1e024a039caa11c2a0f1c333403b80e6001c0cc85ad0392072c252867f00762a7a039c07300b62a8a039c4a500b601fc0398a6d148e01ec1aa407f917a016c551407b8332040a039c30f153d00ae0158aa280e322f4551406d8502079a035c6c70d8609ba034c98b0b1617ac32c405b800e2a7402d80c5153d016e1bb83790ad2016a00fc01f02d210aa02dc05b061e2a7a02dc1af1539011e54e8dc506b202d42394039821e32fc1f780e48067030c04a402b94da00aa018c1c903fd00be67c80bf018e101c0268cbf195a0fbc2fa8152804b0a8c3fe8272801b13cc006401f80b60262003c00700172a7c01c802501be002c2a4801f153a0bfc0188417074a0bdc048402580162a74017800b004a03cc54e82ff0062105c1d282f7006500be013801e804b00e40058aa109ee07340128a9d05fe058c20f84a3059e122420b8077008e0e9452781af02ca07dc0b481fb0a5613e425d81a704520e841d1808907c2163c556840513160a5413980d50b3e05e416d834108f600bc193806909b6052c32740398c361f9c01286c30cc900960128493001500c654e841f035e171404140258062002c3f88a9d05fe009c20f84a3035e0674527801f09f214ac0bd80ff034e069428e82cf017a0fcc1cb86b3028a27fc50882f70b8e))) (q (q (ReplayFast.packedGroup 5 0x192c10586ad1c2a376427f8079012202642da400d800e0214061828104e60a5400284fb0a022a7c15083530002009435385051542005425182ff0a12056402c809700c600d4212805b009201dc07f84fd027e2ab4065805707fa0abc01b845e800b004c75280051c2a001c000801b003a18d41e38e2b1bb22a7c0428d390016122c67c8d0d153a011c20b86a91d72005465f8017000e38ac1e38a9f1bb2011c35480851a72002c000848b02b2016467c8d0d197e06ac31e864b0022026400685b505f601940168083005230ea00bc1ab011e18f410b864b0022026200ac007010a030c02c8281012e0a7c0d0802b04e601d424a401395420016003800b00020a04046805d02d207f402981cb039e02140618005000e021406185130ad2024c179400587c6069c04982f28003001c02c8097153a021400081a1005601b403a8495153d00060038021153a128c54f82ff013a093400081cb0a4a0f8c16281e50007001c061809709320d2c19d833d0d4e0c6c01882b90bda009a000c007153a0214061828104e60a8454f82ff0946002c00283f10026001c00a8021153a021469c800b19f232fc0d5800f044a192c00283e91c2a004404c8dc51bb2134454f8359008e01a40008e550b6a085c4b88e2b0502030c0d6806b002e09cc14a802505fe02741268059012e0b44162831f1d4a04ac040820706ce000c00383e905420a5454f82ff003201f4122807107ca0e0c25981bd05c217640dd82e3033d000e0a18003003e001c54f8a9d05fe02740a1803f0006005402c809707060e040de824f0372027c259824b0bb202a43de88490381007e038805f024a0e3c18c8088802702540f24005800e37146ec8a9d010a34e40058cf9197e06ac00782250c96134454f8359008e01a468684f5035a030c140827305420bfc0008e550946022c0118019006603d4002823b0a6e10fc00f802f0b6a085c0334001800e002c67c8cbf0356008454e80851a72371405a80c300b20a0404b8d0d07b60c1c01d828f002632b40be869d09ea08943258391153e37641ac8023013a1004062825309a2080c2b280870276000470a8069068614940608e2b05f600bc2978207054238cc11d8245009e08542088567042e0d3c25988490b7a30ec021805100e6019a01bc5ed0d4e05dc02b80278ca604d2010c007153e015454e4017800e0a040e481a504dd004e0038013002e07240104015802a00da002c0851a72002c67c80bf0686020c61d8005004d00de0038aa1153a0fa40118a9e802b001c54e8aa107d2030c09d80150a0a0b3c2b1804100fe00dc12e804b026e2a7a00ac007153a2a841f48033007a) (ReplayFast.packedGroup 2 0x1428084fb05fe34e42458cf91a1a01ac00784f5068600242128045009a01dc030813f155a0ff401b4009953e0a5400284fb0a020a841a98001082e1a9c75c85051542005400d801d0c6a3a9417f80851a72016404b80111caa10044a382b100f60022008caa11a1a002c67c80010916119465f81ab0c7a)) (q (ReplayFast.packedGroup 1 0xbfc27d85010946005400081cf0a4a00e422682c5032a01dc25d813f00060792000c00d000e0214061828104e60a8414a8001153e009400a84a30016) (ReplayFast.packedGroup 0 0x2001c042830880032a7400380050a12016404b8a9f00aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490088050000080a0002000000004000820004000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490088050000080a0002000000004000820004000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490088050000080a0002000000004000820004000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 86, 101, 107, 122, 157, 173, 175, 183, 204, 206, 215, 219, 228, 231, 234] 0x490088050000080a0002000000004000820004000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

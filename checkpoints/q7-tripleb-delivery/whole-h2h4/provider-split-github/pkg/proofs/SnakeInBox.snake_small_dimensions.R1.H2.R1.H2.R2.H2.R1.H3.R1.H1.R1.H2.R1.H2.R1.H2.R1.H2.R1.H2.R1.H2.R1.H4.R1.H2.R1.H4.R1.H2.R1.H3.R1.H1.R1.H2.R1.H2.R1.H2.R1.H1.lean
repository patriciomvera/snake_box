import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14b8e6)) (leaf 0x1e62ec59893)) (.fork (leaf 0xe61ac33863) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15787e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a432849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1706d929e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722644a889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x108177) (leaf 0xce595242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee35c63897)) (.fork (leaf 0x13a2344580d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1b434865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1d432855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b43584d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba35462855)) (.fork (leaf 0x15224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1538f6)) (leaf 0x1f22e45a839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234467851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1de1bc3382f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0x12b826))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14c868)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x12222408809))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee65ca)) (leaf 0x1722dc4c839)) (.fork (leaf 0xee1bc33827) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1de1bc35867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844f89d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc48831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1b43584d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10e1c5)) (.fork (leaf 0x1021c436851) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x5602c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x161ebc296)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xe619c31843) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe618c29833) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d61b435863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1722dc5a899)) (.fork (leaf 0xde19c31827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x10613d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021e43a859) (leaf 0x122894))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21bc3382f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc54831) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x168eca29a)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea1b432825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1131a7) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1548f8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a433865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x10a16f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x85)) (.fork (leaf 0x16e2d459833) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 52 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1528f4)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844f899) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16ced229c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21a433829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1cc31833) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd619431843) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1616bb296)) (leaf 0x1ea2d459895)) (.fork (leaf 0xd619c31823) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2b452825) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x18bf102ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1508f0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b839) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2b45588b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x10d1bf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2744680d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1722dc4b837)) (.fork (leaf 0xea1a432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d636c678cb)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5786f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e6f52a6)) (leaf 0x10e1b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e234467851)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x10116f) (leaf 0x11b806))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227448821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x20238460881)) (.fork (leaf 0x16e2d459893) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1646c1298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1b432863) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1776e75cc)) (leaf 0x1822e45a899)) (.fork (leaf 0xde19c23827) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123816))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19631461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4e821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822c4568a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16bed029c)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d197) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21b42682d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19626c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1857032aa)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43d875) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2944682d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce19431823) (leaf 0x5b036)) (.fork (leaf 0x1762dc598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1626bd296)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xe61ac31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1131a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2b5)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043c861) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x151872)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023045c8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14227c4e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c457831) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1696cb29a)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x181efc2a8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c32829) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2844e89b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021c437851) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629c51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x17e2e45b897)) (.fork (leaf 0xea1b434865) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18628c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17aeee2a4)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10615f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x116a2b)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c688cf)) (.fork (leaf 0x105177) (leaf 0xcd593242))) (.fork (.fork (leaf 0x102151) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22e454889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822c4578ad) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439833) (leaf 0x11d80a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x160eba296)) (leaf 0x1722d4598a5)) (.fork (leaf 0xd619c31843) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1578fe)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x150870)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0x10a177) (leaf 0xced96242))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x37c3f8600bf1742d84f03e)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x129822))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc56831) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d86a)) (leaf 0x1722dc53837)) (.fork (leaf 0xea1a432845) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17def42a6)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234467891)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1c22844e891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 58 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c8e8)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xea1b432863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1776e72a2)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x108153) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e22c457831) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e8ec)) (leaf 0x16e29c4b837)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be35c6785f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678cb)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b43284d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe21a433829) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d2394628a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2b45288d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1151c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce19431843) (leaf 0x5a034)) (.fork (leaf 0x1e62d459893) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x161ebc576)) (leaf 0x1722d452895)) (.fork (leaf 0xe619c31823) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x102139) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1161ed)) (.fork (leaf 0x10e1a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2b3)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x173ee02a0)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a839) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe1bc35867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822c457891) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x168eca592)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023c4768d1)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1816fb2a8)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45282d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1021c437869) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14e29451883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca19431845) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc32855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1b235462855)) (.fork (leaf 0x18624c41803) (leaf 0x12789e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a6ed2a4)) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631c61883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4780f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c456891) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1a433863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x121892))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1d22c454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3646b897)) (.fork (leaf 0x13a2444688b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1568fc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b635469893)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61d439853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619431823) (leaf 0x72064)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1616bb574)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1c61ac33863) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x172ede2a0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219c23827) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x202384688a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x122814))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1686c9590)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ca1a432845) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b633c6588b)) (.fork (leaf 0x102175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x114a27)) (.fork (leaf 0x10d1a7) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x154878)) (leaf 0x1141b9)) (.fork (leaf 0xe21a433865) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622b45288d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x108a0f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1822844e821) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x164ec2298)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea19431845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x152874)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce1bc33827) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1822844f899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 51 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16c6d129c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xf21a433849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021f43a85d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x6604c)) (.fork (leaf 0x1762dc59893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1626bd578)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b7)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c457891) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb594)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1dc39867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15587a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d21a433865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622b44682d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c437831) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629c51883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23544c859)) (.fork (leaf 0x1a22c448889) (leaf 0x12c828))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x4f01e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x17e2e45b837)) (.fork (leaf 0xda1a432825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21b435865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x153876)) (leaf 0x1722d44c839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a632c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b448831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16fed829e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433847) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3446788f)) (.fork (leaf 0x106a0b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc56891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x188f0a2ac)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11d88a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x36c05180a9102502763d8809d00f2036a0fdcbef0122026436041f9901e2fca04ec7ad013a1ec20fbcaed193a2bd2015c3b917ed00961e883a080332fdc17a8019086e10bc015802501b107d62b583a083e7248c49480d683e311ac23680d883df12f45fb41ed84ba054c0cd41eb88c630d422e41e9a0ae41645bf41e7953a2a8460341e594c2297c06b41e39c6e39320f0c9cd190e272a072cbef04ba03920efd04301d641120eec0e517dd076e1d08c61073907663a38af083af3dc47c241d59faa03a47eb41d3963e2bda0e5d063039507464208bf4837b06f483641cb837a41aa0e4cbf503a22fcc4238840838f2bc46648aee838b1dfc0e1c7bd0f82301a0e0d01108de404a0dfc95518f6254a0ded06701da41a20ddcc63074906de0db8bee8367262c0d941b997822f720dbc6bf19121b020d9c98901ad025e04b80a501b506c604c80da835f2e545cf8c06835b26443fe86550c0106ae3188bf483530b2416180d483030b540c040b9938602e44e441a797ea2e9c41b41a581c21fc437b86f08347038437b874d0de1067e48289c2833708cc622822c832b253c6568952832715940e68171045106464958b17129506164e98184831f28445068c06831b0ee41cf818b86960d3406a4187817a26ac0c2c9d701b5060616680d482ff0214408417d92de25cc06b417b87ae274c4e640bd934e02f44d5417986920d1c06a4177a1124262093c1271dc905d60938ee282cf049c7704163824e3b7a079c0f31bf505860798df882b703cc6fb415781e637d20a8c0f31be504260848dec829f04246f5414d821237a20a5c1091bcd05260848de4821f043c6e74147821e37320a2c10f1b95050e0878dc88283043c6e3413f801636fa08ac1151add04f608a8d6c827704546b54139822a35a2082c1051a9d042e0858d3e826f042c69e410d821a34c207cc10d1a5d03d669080f501f2344a099c0f51a1d04c65be8615103504be3db8c7b0f6904b638b87b482571eec37e878282531b6c36e8c06824f3b640008eda824b37443828dd28107020c03e412394ce29a406b4121830a1e1200ccbf705da006417a411f8f0631d43c0411b9a8e352408cc61717e5043e6e180e11b8904266f08de3020f1c8c5fa41039ba230c46e940f79bfa37fc3a440f39bde039c6f840f19b5e36b46158d84801735cc0058113022a36a40788d5f1ade35fc0058115020a36a40788dab1b22364c6c28d7b1ada04646ae40f19b3636646aa8c291aad002e08d811f022a35c40898d63021e354c0858d45021203cc07b8103020e03c40059097212a3352005c00b19c503c60788cf0820f041c67d41038206342207bc0f71a3103ce0798d288213042469b411f9ae6360a08dc115022604146ca8d971b0a35cc6bf8d6f1ac204666a78d47184a352207ac0f519fa037467f40f581ea340208acd6501c6359a089c105021e3542082c113022a041407c80f51a46349468e8d111a263434680806119fd04560868d328227042c6a0410f821e04340848d34821f042c6a1410d9a56000c696410b9a72037c69d410981e6041469340f381ee03cc68b40f7820603dc6834103820e040c67c4107820e042484a909319a504260058ce0820f03c4677410581e603e468a40f381ee03cc68240f7820603dc67b410382060414849909119a104160058cde820703c467640f981e603d468140f381ee03cc67a40f781ee03e4848908f199d03e60058cdc81ef03c467540f581e633cc07a80f7211a422c66540f78016336207ac0f119cd03ce07980f5211e423466640f58016336a079cce901e32fac672400b97ce335a004c00918e6002a077c00918e2002a076c00918de002a075c00918da002a074c00918ca002a003c0091896002a002c005182e001a073c005182a001a071c0051826001a001c0051822001a000c001181e000a070c001181a000a06fc0011816000a06ec0011812000a06dcbed17d2300a06ccbeb17ce300206bcbe917da2ffa06acbe717d62ff2069cbd70015033e5da800a819b2cc400540cb965e002a064cb290015031e521800a8183246400340bf922e001a05ec915000d02ee48980068173243c00340b7921a001a059c8dd000502c646a8002815f234c00140ad8e7a001a055c73b000d02a639c8006814f1cdc00340a58e6a001a051c733000d02863988006813f1cbc003409d8e5a001a04dc647000d02663228006812f190c00340958c82001a049c63f000d024631e8006811318ec003407b8c6e001a03cc5ef000d01de2f6800680eb17ac00340738bd2001a038c5e7000d01be2f2800680db178c003406b8bc2001a034c5df000d019e2ee800680cb16d400140638b5a000a030c5ab0005017e00385a90009017600385a70009016e00385a50009016600385a30009015e00385a10009014e003859f00090136001859d0001012e001859b0001012600185990001011e00185970001011600185950001010e0018593000101062c18008807b15dc004403b8a8e002201cc4ed001100c62758008805b0f94004402b857a0012014c2730011009e1368008804b051c002402382060002010c0af0009007e0558004803b029c002401b814a001200cc0690009005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2fd438a884705490bbe37e82a9108e2fd20e4c1c917e90bb6314827085d7185444b869883931c540e442e991160b9204ac275012a082a173cbf7095e00fc14142e58e8621f2171cb2102250b6658987c10f610b364a5894f016e0272160c6130542026c4d5426b87f209aa15fc40b081203520b7c03502de0a0215eca5914b6035a14cc7e717e50876480829283d30a645fb41a99fe6401a0adcfe51f82056a0bccf9f1f5d05de7bc8f8a829f3d4c7b4414b9e523cf209bc137029505267448e9c81ef397473940dd9c2238a2041ce111c4500be01781491c49014606f801302f2020a017c14101ee384a007c00f001a037402881a9005d036619c895d12ce0cbc06c408d8a7e023207ac0f5029d046e07a8d9f023608746da414181ea05040bb8da083bf077c0f44219843207a215dd00f203d0ae6806901e856f3fac7fe41679f72059a15acf971f510ace7b88f8685633d247af42699e963d7a12ccf4b1ec1089e0028f34824f3aa409342259d56049a111ce811d2d002e0058e4482c3002c721414f9b3e050207ac14f01ea35e20a7cd751b1504568378114828f41bc83a410b821638b2099c10b1c55002e085800b1c5d04360998e148217088c0a38161029e04340858ddc844704cc70c42218266385a08ad073022906f683281bc83d341540f4421fa0a209a20efd02f03bd086681681de83ab40a410c4175a04a05d20b3cfc702cd058e7e2816282af3f0c0ab82211f9d055e0ea8fda800b3bd400241519de6055a0a6cef10299052e776814a824f3aec09341439d72050a09cceb7027104de7598136829303dc70741419b66046a07bc21d01ee05440a48dd51b62050207bc0f71c0108766ce81779aea361a07ccd0d01f104f668580f8822b05dc08a813d20fd045608a908682ef05dc10e813d20f9087608a908483bf077c820821f2071077e0ef904a8433086481f821f206d08660ef904882eb05d481e821f206905d60ef904682cf059c1108fd282cf07547ef416382c608847e8416383aa3f720adc15b04423f320adc1d51fb100160ad8005043a3c12002c0051e25056e1118f2082af055c0ad821d1e05056e0028f1082af088c78f414d829a055c10e8f0082af0014787414d84463c720a5c14b029a087477f414d800a3c320a5c2231e35049e093814b04b23b220a5c2251dad050e0ba814304b23b1a0a1c2251da904e60b3813904b23b1209cc2251da504de0b1813704b23b0a09bc2251da104ce099815b021a37640a6413381ee381208dc11b02ae052c0a18dd6823703dc70140f98272086408d813701f204cc11342af82be08c2077c0ef17762f62088c0e107ea045c08842158f7e0852100c0dd04010a16000828b07e60a120dcca2514660e92004c009037106b606f81ac855b1a6c63f86a0855708ac61e822e85532fcc40c8c81102d0a9e1db80ef0956155c2be42a5907e2fd2151c83b17e90a8640a8bf2853b204c5f9429b907a2fd214bc83917e90a4e00088e08523038c324428f80020a12146c0030be103a60748a4885130384088428781d20fb2073c0e70e7d01f606f807c85070bb45fb428181ba00ba13fc2eb17ed03ae07584f284fb0384378427b85ea2fda13cc0ef17b109de0048bdc84eb20445f942738d8a2fba138c0df0c01051635f8bee82771b045f7410d828a04ec6db80f11b5a36bc6dc86d51b36367c6c48d73021904ee09d8271027635cc0868d8b1aea04e410c811b026e03e411381331a16306c68642719b0a36246b9810c84df2fcc30a8b7d0e0a2042136ce310f8638ca135c3fb01a904b63dd812c844f089c68f41e983d24172134c1e920b504ee09d8da48237046c6a5421984323562133c2cf05a62c7c575426597e6184c131cbf310922052130ce83109a3a1212dcf9b13b23e7212ccebf04663af212bc83717e909561788bf6832b254c0ca890908bd094e1d18c570739094658f81f315d5092e4ea89d1180d091614a851b085d090e5fa862d034d08d63a6875301ad08ce1318bf5117a2fba118c23b045504fe0e781cd01a9044e39087ac821f1d843b180d682130fdc253842e820b03742dc41038eba1d5c06b40f397e6206464888148017040c11880f30212042c6ef810f001635cc0828d7b027e03c46c6400b827e03c40898d911b4e002c6e0423181ee3822081ce1d1c3608c470581028463042c6ed814f02c2051e07b8e068217051c118813b1b4e042c0898d92846336f409d8da31b32366c6dd8daf185a36b209dc10b1b1e35cc086c0f51aed042e07a81051af903d609d82310466042c086822701e908ce08d8d4c846308646ad42279a36176c68e42259d96001c76640059e0e0014784422397ee3c541698f16844308845f78fc907ae3f2a110cfc9146e3f2a10fd03103de40ca09ed07901de41ea08ad0810012420a089c1051b02045410c81131abd041609e821f0236041210fc2191ab9087677c89091df5086e5f98b7b0e06204210ccd550356355a10bcdad1b5e1b9436f80da81b3036c07180d8842b170c3c2420f80020b2c1074213929625542e7820901b6256c603420992b20822108cb0f15f62bc2107c28b050908365f9870317e62dec44d88168417205c5f9420992be036a103ca53040b2bfc5784203805607fa100c64d0b7e16e20ffc92512560e7a0fecbf316fa204a051cbf300f2)) (q (ReplayFast.packedGroup 6 0x9d21f5c5bb02090fa61e883a8856f08d410241a3809201143f181a282cf059c15b43c19f42055e1e08fb102ad0a763df829c87cf1fdc3fa80d682f33d3462f8f4e82b705e40ad43e594560a8e5098a0a8323241c0c8429b8536324c15143e397222fca1ebc6550c121f941eb43e182b2057406a430182fa0c02169cca103f104061698bf681fb0c5407e810103e10f7e5fa8e6d04c239dc7464009917e00221eec7bb0e2a1ed21edcbf3108e03d21ecc981130a035a1ebc9850c5609c21e9ce931cda39da1e6c5d70e8a16fc08243bf877e3fe20dfc61101b5030606081be878f2e9c5b543c58fde2df45b5401997ee0a5400c43c3920a0a4a1c6c23305490e2e5f987ef0435047608e846d08710dc61da834506190bb632f82ec82c305845fa42439156090a113c70315fe1df2110cb7d06e908661b889a8827b04f410c41678716059a0adc38d0716056a0bac13d02e9055e1c58156824b04941104137866204da0a6c33102990546198815082830cc41134133824a04ca086c1250219042e092810a81f3049407c814081e3049407c80f083bf04f40ef41d5827a075215bc38d056d058e1c5816287830e347f343bf871a3fa21d9c6530cae035a1d5c6530cae048a1d2c48b03de071a1cbc887072d0e6e0b2816901a90e660b8817301a90e4e10a85c30f7e0e4a143c323050e30121cbc8b30eb621f21cac97d12fe035a1c9cc8f0efd0e4616582d101a90e3e31289c6860b2c7c04e8304864b2fd45d287210549078e6d786d51b5900be07c8125005e09b40f1432386460c946024389944a282a14bc5c70b7a041212bc2971942095a0b0c7e917e502165198a2503b5002e0928161071e387c042838900150e3e099800a810b0214705438d9fc229ac7f14125824a2fca09ecb1f207503e607c85c502790e2e7df8a1b1f790e26086810a870f197c313827082a709740a9438582be0e06266849c86ff05ac0b68aec86fb2e9452e8b6a86f7035c08186630ba604121bcc3b507510bee32f866301ad068e06b81e50e3e068a0a2c2fb17e9030606080b71399018e06b82350dee031a019c033050101860318061028909ce139806902890dde5d3833c85ff2fd431082fe86eb07a430a89a686e331fc4d7436d899e12721b5c90715210da60f78235038d029613a80a505410bf65f9889705f90d7614f828e86a72fbc2e781b6869300dc140407380ee01cc34b41b797de18b40db43478a26144219fc6d90dae301a189c7bb0e2a04ba184cb9f06910a763dd80da8123270c19489cd0122036a121c7bd0f6109065d3862d1385015e5f9805716f906d6471829280f7024c03d813a834f401480b419d97e6212430980f482372fcc4488845055103d65f9829d191a0a82078c0f501e2046a0cacf2d1e8104c637e809b912e04c2042ce31036a38ca02bcbf506ba0c341d18a33073e0d1c5d3809b17ee0b4416582cf06a60ddc5fa8ba706a628cc1b68057120e2c5c1ba831680af2fd45d3805706d213845198bf5174e0d4c1b682ab047208fc11d8241010a2c3c5f98a3317ea2e9c1a4833d0c5a090c2e789c30612041c49d8b01032a0cfc297831507960cb41b7813a810b2fd45d383530556090411d84e114660db45f98239047e0d245f783cb04ba0f54114816501aa0c540d381ab00fa021405a82a103ba212c42285db033a065403c895f00e60dc202bcbf5174e0d4c519809b0652036c02b816d045209745f7862d0b9e0c4c1a1405794662fd45d38349067a071c10381ef05562bec5808bf3047208fc5fa8a33061218b402b8bef0a360a541e583d506d50dde3a38b1f059a0ca42e880da86eb01b44a54371863a1dfa0d3cbf5174e069c4e18107129224ec0ca436f80ea1dfa1b6cbf5064d0dae18a843686132fd44e4830905350d4e5fa833905561d1c58f83528137026c5fa436995aa2b445b5436793ae188c4e4435d87722fda18dc31b0f01044e0a3811480d7044c390806a86b339647304355969a2d24575435397ea1c5415280a90f690d4614d809f04ad0d2658d8008868f2fdc1958bf317ea2e9c19e8b7c849f093c1164343929e32ac4a841538476054c116433f8b9e090c4a981071212116219ccbf3108e0ce204dc6251392026c14d431588d20c5219ecb6519922d8a19dc7211632044c035c06b0f690cd6422833486732fcc120820b0df90cde13e80d6866b212c60343339f263e9203fc07f00f9027602c805300da0272198cee703d23ba2197c25d02d608a2196c06f00ce04ea195c3b9073e0b44165813e865323ec4e680c112a90c9e18f8321830a272218fcc870c4a0be20bfc3b5073d031e3be80710f05015e1558b0115f606ac5f9824100a6015c3168bef04ba08a40b280d500fa186405a817f054207743b98769109621142ed831d049608244d580c705190c7657d8b01180d0c6e646877e86332c640894317920e2c5c4aa431588ce3012189c06d00ee04ea187c23b03d907265fa82f1190e072216ec84901b50b5e16e82d7027d0c361d18c5b073d0c2e3a0874501ad0c26422824a860f0c0c65583058ba22c7c4a843038ba22c7c4a743018c1a09c20d8cbef0c5a272405c81b104e50bfe424829a85fb1bf413a42fb9092189414d42f597de28c417a42f9830a036c47d89cc85ef23ec0bd42f597de18b42ec814485e708a461d822e85e3) (q (ReplayFast.packedGroup 6 0xe4070889d112608b411981c90232051406d83070ba2258c4af8237180e03b4016403997e618545be827504c610a418385d108720d8c11b8469007100de56f8ae507f1009e26584c3099a038c24684870922124c2478b2517ee08f4179822b004e2fcc0708b7d0c2a0d1c27d811d006e123c2488487091a130c26580e317ee08f4249822b05e6009c1a3898d17e62df456f8ae507f22fd201bcbf50fce0b4c0528429006e10e4088818a868f00b42948346866301a434b42a78bae1eb213dca2507f5093e4ae80da846f08dc127822d046606da016cbf70662301413d802d075108f611e82a6849f08dc12743a7920e0e9a220c849108e0cd44ad80da874f28c43168bb108290a9e28b82a680732fdc01c833104f500e601c83a68223110408843a78662301401683a686030f8c5c6842e81c7038c1d58bc917e60afc5fa40e39792038c5fa402f88d635cc017414f88e2053a159c4710565075e23881d681e335cc078400b88d6002c72a8e6a837b0c040de41cb8602072a240c4711ed911d62358e52869311ac728425588e23dba079c92508e90366079842a817701cc0c280db017626b201bcbf7006e095406c83490bb60d0a23fc0a5030d11f61e8839c85bb211c16e400f806e003a144c117051111ee034895088570a8415483e3085511e601b828088ef10a413a447594262f3c32d838888e72f3c32d887c807710bc01d843285cf2fdc1dc82e684d7176458f87b083030604135417982f23ce2180d05f06024182238cf6312ea3d921e9ce7d07a511b613a8097054111ae72381611c910abe1dc839e829315ac1574137829204da232c2950a3610da1e6c659124e0f32230c3d1074111761a7839c88b3099c57540f99ae603e20f1c3091e8903e607c80f103c6366a22bcaf319662bc21d6c3c9075e0e82198c3ad0661115621482d288a704e47468ea088a3143c283822a8897112c5af444d87e209121b0c7211521098e131836086c72fcc3f38a1316fa1854039836282a31854226413982a204e209bc151026d050e0a88142844b0544112412782a2049a227c51b07e210da226cb7d134d112e6518b6887cb19441f2426b84d6129c24e410397e6185408141ff97ee0d041d881fe8503013c14043c793060f1a224cb7d12e22d8a1feca5707f90d6674883d304c20d621c6c22d0719111e0f78a6d14d610ba204c5d1081111165d8862b0829110e47d89d303c110fe7a689671e9d0bd617a88b717dd10f6493843b8bae252a215c42f08531c145f941af835e0be2213c36705f1106e2e887bf0f610af63dd87bf08360a720dfc1bf030d012602280490e821be438d82bc802f005c008818a884b1fc43f980d681cf1bf442387bb01cd108e04e830688431c7c13e437d8fce0df20a8ceaf01c23ab2085c1510216107c713410b821638fa20fce311c66310470f433797e62dec13a42bd857a0cda20ec34102fd106e3088186883324042ea80d684e3182c1384417980e212c5c282a0882b270c65a89c487f728cc1ce43f395ea326c57543b797e62df43f380f482072fcc5be88970fe2040a1cbc7770ef209d21c1c9ab06d30eec5fb436384ca0d8605280da86bf1eec37f87828403011c100435d83e60f321abc0990d2d0cc61db8c04836f2fbc51881b6840308d41004223844639ec73642ef9b3235cc078414d85de2fca09cc139029904ce0998e3e82a3042c720400582a20cc40028f3686570544799430982a23cc2090c5c502410c065d98bf481c3227c5f94015802a0382176c04906010a4e0268a6703e607a414942e98c9e0e5a0e4c16103910b061608bf285ab25b430682ec857f25c41fd4009963a002215bcc45065505be16a816e80a3003402841a3809a068a08cca2f0611022e08c8be70115037609280dc835b182c31581ac8037006c5f98bf50ace104a00dc01b06be0d5c0ee425784ae2fd2133c92f125a035a10dcba316d107765198a25074506862098bf482c712dc2598c0482071bdc13a40e3915a1fe4174405597e6185444b821a8037006c5fa40219f6a058a00fc0550501006e00d892506ae0e0c1af801b0202007c2b3839e803f04044b88ba7082218ac1cf81f30ae21fec5348b5e80370d7c1ab83f317ea006c00f802081c30afc1ae4021873e2fcc20981cf039a0e445fb401f988a104c5f9401b97ea038c1ab80210036007c1c1836306be0d841f980e117ea0d5c1af83f3082903864b88ba708222734315862d01c2159c2098bf281c30e7c20d8bef12022e9c4b8807d01c229ac0918a5316822d7420c81dd0bb6040c08783ab020a2fcc30a88870b76029417c410384521d4c5fb8391004610bc58f83a481c3240403e80e108160e445fb40e197de2e9c4b880e101ca09740d0822917920f145f940e182062c7c15b8bf704ce0e441678bc901c20da406b842f0bae008c20b82cc8837104c5f944198466097458f81030bae0b3220bc23304510ade5fb8b1f059e0ada20ac30d0ace2fcc209c97116fa0dde3f38376882325c45d389c8880725c4201440f8b8a0a0a206c5bf044d0ff637d827c8147028c3d943f387e6195432c83fd17e910263df87b2880f2ef413ccb8b04f1101603a80690f6d100e09183fa87fb25b45e3812317e60fee5be83f98fce0f1a1fac1a301ad0fce509896d178e282a1f6c3fd07fe0352169cbf305a6) (ReplayFast.packedGroup 6 0x1f8416f405380ba014a01dc97100750a6e14d8bf4850b0b0c14241d197ea0744152422592e60892124c563059e0822102c747040903fe20280da81fb2fcc3818425112e0cda07dc0fd01fe03ec0f8420d97e61c0c3f380e1041a031c16e422794ba0f2a046c227011a0922142c29f05090f7e535820e87972f1c58b892507e50e565258394877728940f0419f9452067a03fc08f00fd0ebe5fa88af04ad0e5658c8456870b1f8c13e401f8736007a1acce6117ea39f41ac41bd847606f21a3cbf3112e0d1a1b9c29506e50d6e514835a85330a645fa4351895e0e12190c35106410e1e0c58386871b075c15a42738772062c1f441b184e606c21c5cbb1071d02a65f986fd0f0602a4154438982d615ac24e41a7a00207040d34297852e035a1c3c3d107390e0e07c838285c32d6c5aa8aea84630b8411842559eb609521c1c0dd02250df60e782f286f72564220436f87720e7a1b2c3af07960e8a1b1c3af06290a3e0e781cd027e0e44147435d84660bca1adc62d13910b7e456875b05bd0d265138baf117209da19ec46f089d0c661258303939232ac4e342df910e11ca118c2df04610bbe1778bf285832fd445687e105810bf6027818c846304fc11842ef8c2a221c05242c197ea1c5442382c085db1f3c3d741d1990e07420e5c6110395051e2e88967068504560a381148583074464382f0812f0f7c04b42bd99560e3a159c6130c4a0a42156c2c507d1047652a811c852703c4041423d9eb609d2104c34107620e7a0b7c34b069a05ba074c20901d106de5f785d9116e06da074c6e301d1016e4eb89ca80a7016c02981be844b194c11e41bd87c2066a0ddc5cd0f61044632b80430221013650981ba809301343fd8048800b08940024127824e00120a0c1270281051e0de814684ab0954159428384aa3e0a13ac2551f0104ce09984748217042c23a42719c7a0d22034c0bd00d1093e133837a843f1d8c10f40ed92f203b208ec96f023908060218200802b004400a424780960a4a113c0e1048d03664bd80d882bb1f8c13a4121885204820a5c4550295003e0ae800e843f175c456831883f30d041da830c82ab0b440aa847883770eec0dd821c83eb195432c80d68397275c4d64025858a00920e2cbf5176218b445b872104ad054e17780f902a63612067c1bd019d06d613880d6835f105c5f94175871a0384150416f87c208aa0a7c909041d052e2198c690859050e7a68f4f087e093a037c06f0d3103fe07f80fc82733a940a141139c760d2206cc60d01b1040e7ab848081b31f941c340cf822603160ba821f0395027e7ab84811ef9025e7508138809f013c0b740418dfa0aa201ecb7d06f900ee52e8bc917460f1201bc14b029d00c63f187e501ad00b65fb83b90505009e1d081db0705001e013848d090e12442478b2517e6040c30a889716fa00dc1d58bc90cb6195c3a8838b0ca61fbc1ca809f04de10ac1b7839f078a0b9c1ce803b085e00c401e8365019e01044d581f3005a27445cf8af7000e0c72044c7e717e900de5fa8971099e1d1c2668bf316fa225c30a848d090e1244249848f164a0d8c16983b70826212401b8ba708521bf4181842f046613f4114407580ea1a5a034cbf3112e0bf416080da80ab10a43c24027804e1234243849100aa286c5098c7f142e28642078bf30206225c3a381f906ba0e540fa8a3300d22b0c5338123060a1dfc21282ed0f7a1f0406c8089035d01a602a8a1b0922284c0138bf3112e07d4519848f073e040c267835d072a121c2078747044e2df41418a19142e31fc2468493164a027c03481610a1e11245b08b95173e2b240e2406997e62df444b8229045608cc0628bf5055a0b4c1db844300d2025a04fcbf316fa225c5e487ef16c209bc27d842e80ef23e40da405580aa225c5f94055813e05844b88027091a121c248848f164a1d1c5f9805504de18545be842f09fa0cf42668389057a11fc4d589b700ed0af61ad846b073d027e04f889717e5027e15e8bf316fa25c404f834108262fd213ec71b04f90d7e3a38aff06bd0af621b8bf316fa185401383fd12e21244249848f164a0e241cf846b057a0fea235c3b117ed10e612589aa886f124c24780e1111608aa213ca31084d0ff624684870922124c247836c87f72fcc5be88970c2a1bf41698bf487f306ac20a4389978e24941c4436f886e10cc1f1847686bb010c1ae42bd8e8e26ac0c389d113aa170c18286a315f62c043708069180e08cc45a822880ef170c1b786a3159601dc23d41f98f761bf43c2409f804e133c3a384cd17e61854249848f017a26ac15e89d113aa0fe43a38bf302561bf40fc809f10a604bc18e8233116a08a21fcc1870b860c143518acb00ee0c1a1c7c9d7071d08f63fb823c86df170c1b786a287d708cc11443e5914e22e418e436397e62e341a3c70305a50c163df85c30efd0c0e1818a331956021410e8305030d0c0e04e82f880df01bc34e409d813a0c0a173ca1b14260e7a13ac7570e360ff211ec62b04e108de4b68326843b286c50983a0823b239c10e4119946a09da079c96d01e504462e5810f07d6035a034c06900ea1ec2076cbc701c724941f24027804e2fcc2098bf480731f9c5d2833c804f038c5fb823d09220b9c013816117e6143c5fa8b7d09fa133426584c3091a121c249848f12e209ec5d38443006e)))) (q (q (ReplayFast.packedGroup 6 0xf1c00d8bef034a000c044825d17ea2df4114850f056e2f1c1e3819b0672080c5d3850d12e22b441958909041e040a00dc01b156e0cac0a7810280372f1c202400382ca05a40c58bf507e2021c0d28bef040605b412d8f89204625c45be8d9b061e382c078810d1d32094407b825d1cae0d6409c81b91cc23ce43f3829f174e006c117842d047e08e419c8bf70286031c0f78f2503c6095415a809500b22f1c06d83c700062adc195890907be0e6c06f807f080607c42e585bd03d60d0c27a807900aa0a4a063c16d04062c7c0e3409583820fc47f890011f5a0d9412983d502ce025c18a82b91e5a11947a082471ee6031a00dcbf7053e021c10182b700b2225c3f38b7d178e0f1c0b4813f051613f40b6801b088e10a430a82d2803706945f7830f178e06fc3f383f112e22df40e38095029a2c6c21480db0526000c0f88615076e212c422818f01de006c21c4087834a2fbc101816d12e209741878bf714a62bfc1bf8bc7056e094c5fa822f1466110c106404f834a2fbc12e816b065e073c267819317ee013c0c0401b8772146c1a0808700360dca087cff5021d06e67928258834f24041204111877e0aea087c3bf2015002e00582228103079404040b58cb6043a030c9210505007605a801c8087010c0228060811f0fbc127405f82b2023a02cc05900bd0046006801081f324a40884083810603e20d2cbf702ae2fd40d2415787de133c13e4103806a04fa025ca2f178a22d402540cf9e82031e7c981031f4a00847be83bf1f1e40247d0901b02ae07547fa81df034e033a054c101120e00ac0f98445144a06e204ac0c7012a02a406d4283944a24044ab427d894e0b7a016c2cb007e12ec145802c82c72fd44b88ba7064103ae0b180ea84ef2e8c22442758dfa0612123c23d05063dcc08182091e820b1479c408b9e5a022a06ecb1701b9074e4b78288835f285c0d7408b85a2022a0dfcb0f15f62bba087ca2504f903b64b88b6a815f0d041d882ac811b14bc2948c048103035c087842080972c545d58276808f159c198401997ee00644b88901048d006616784010ac60c2c04683b10a360d044b8839f008e012c09184a70e8e00045e381d301da2bfc5f78399003202045d38bf4810302045f981cf02c22df45b2408d92e22fd425382cf0802158c000830b0e9209d41cc834d163e0b9c1b684090ac60d341738971015e02344cb827b03c102360df8b4f011a2fca0dfc9710ac6238c0578409069a0b9c13d81bf03c210541ee8999105201a21b6c15117e509d60b5836c84e308cc457822882f3116c635845e81ab12bc219408b847a09d40bc8f408053004406a401d803a00a4045408d8c2a01a2045c08d0115044e0708885045503760f983f2810703740898271083e020a0dcca330372318c1d0437b8c5a0c22198c25d04510cae512809080b7188c02d43099462105217ec37b05b90b965f98615171a0d1a149c435189e10c2078c0f1022609c420f829284db382c136838284eb3d7413a42839eb60a0a168c32b1e8d096618482588217042c73240f78216399a005c10b001500be01780f681f300bc73140dd81f20372092c0f9024903c607880dc82a710940a942c98ace10aa0e8c7eb03a108c662e82308513297c198403d92f200f2099c2c502650a064c08380811f0ffc047405f80be0a22008c2c90021076625381d8822301140884127859e158c17e410d821a3a642208e67024e04e472b8358840324a41004035806a05a4168828084a303c409242018baa08020d2cbc9110a1f8417287510756194c0d2825087fb2fd4736826107f911060058e670445054e091815285d31f845e482e88663248c1e1406780ce0cc221fc3b9059e0e82048c06d0121106e590841b025a036a21ec2cf031910de3168a29138501b6036894a84af095c5fa427d924a261c5098a0a82a7035c37b827c82670ee41f4410d821604cc08681251c3e054c705403d978e00f2219c2cf0ac61272204c41b19261022216c0e1110a08ba215c3d106820ea20d2c71b0349047e57f811e800f001c0f489a6882f0ee41628460814302ac05087b284d3241c590843c84b3096413481791e89020e07c8082860326b40f48300854725b415143878aca0e1a172c8ad05c9103e5d1897116d50ef60448bf286c70ef41b14405963e24945774381944a24044e1424f858e0e02030c04717de22dc1278a2900c1095e45b862d04ad0ff673d8e9081cf1c54073436196320d82036c06d12a90fee3168a2901710fae06d82dd0c4a210a1c0c4a707010c2e25380070939070e0e187b4820b24bc082427d861609f2064c94b0192254a1e5cbef0bb207ea1d7c3af07d6095a159c2dd030a0acc06d433b8466097419d43bb8c4a275c4e74011806a00420cfc62d1762067a1cac4a7163207621c4cbef0bb228c445b862d027507660f781d883a32fd438d88ad05ba074218dc747053a0c6a19bcbf316fa1854150422d846622b41164289830a23ec4b683ba811f073414440818102023c03e42e3961e2c6c19a42df859e0e22161c2cf055d074e49281d2857b0b140c8421b9746086c6518b5e854b08cc12e82e280c318b4030429f8c4a275c5d38971057a104208ec923023909ce3a38394826704cc718810b021a382c61f8e32803f0b1413940118022007a0b7cc6302dd0446023811080bb) (q (ReplayFast.packedGroup 6 0xa061cff5035102ee81180c4815f408c09e408381060f4a03bc1e500ed02061f3808080eb159403a40a5915a0d7204bc567015d01060208bf2806b2f0c04b4009946a002200ecb01003900b60168bf6800b2fd4052800501fe2fdc057803480ab258c19a4035814a001407f8bf700aa09241048341076204045d38bf30fce077414a8897006a0fc458f87470192071c170832903de0a742268465024211bc13f80e7028e036a01aca53006901565f987e700a902962b380fe812f2c741a4408d92da117203ac40101dd01be5f98615143206ba002c0ff0ace0012030c897042a1744039806f0dee01840fa407193a2287c50b80e8804f01c403a400597e62df45fa87e701fe25c430a8f7317ee015407c8e991f120a7c01381cf0a1e13f428681cd072211f41738221068e225c137842f021212ec002408b82be0352034c97117e62df430a80bd0442143428787e717ee07b40aa80e1051e02941318909017617444a6402781fe2fd407c8ba717e62df43f389710c2a2fdc01380ff17ea03e45f987e700aa2df44b88bf707a20b1423e821d018601a2013c027065e0b3c44b807900d2098c17b804c80d32fcc30a807900d1009e58f8bf317ea03e474c87e700aa0a7c7c48ba716fa25c430a8f73000a0bcc1ae825d05e2225c3a3839700f2071c1318185020223ec0bd8026800b096c6c281251cae042c5f983fd0272023400281b903ae0ad479c90230fce01547d68b7d0c2a4004076826d07b63fc473081431e4a07040b380970572022c79680ce81f32fcc3f38ba716fa25c430a888717920bbc11283c50542100c1d580f90ec621f40c2881d0605046e1c882e681fb1b8414640ed8c2a047407680fc82330ecc0da410d95fe2e3408141058fce211c09841038c2a04ac18281868137214c04d408f8732023a07fcbf308262fd207dc1f501e103b644b80ec81e316fc1754049963e1d1c02481f3040d03be163835081db1d4c20640eb8e322ec454c8b1714960daa02acbc700aa2df45e38ba701d9026604c871b01fd0146091805081cb020c73b40e397ea1f9c1928361108a079a068c0db01932fd431288490535031e5cc8bab180d01fe16d807e81870d2c1a6839b008d02d65e780b480ef035c0f98076812328cc1e88090815328c44c481a6812b260c5d3835a811b042c005405b9b5e36b410b86e700b5021e1e881da80ff05c40b9838680fb10241934079963e1d1c2044055924a28940d680550245018e2b3820880b71ba40f3400180022fd4209405796fa1f9c5d280ec80a32e9c02840558cb20a8a004cb9f001101465e389830895013e4c18bc714ba086a00dc96d003500765de801c80372ec400d404595fe09ca001d02303a900060008003074e2fd2014c981033d00062b3800080231b6c18e400197ea2e9c0d28029055608fc0228229049a097c001862d002225b4514800109ba0ebc20a835b020e24244ec817908d2119c1b180fb062a0f241438bf6808b2e9c0b281690316000c3168011145210544848029000213740d282ab047e08e45fb83b9058a01141d48199079e0f2418a8178808b0fc41dc82c507520f3c1e4831508c614a4046832301d500a65fb81cd0002073c014834b050900465fb81a50ace013c022822904be0aac11c823f0002137400882c507720eb40c683a1081604d4188845f0629013e2b3800102ca05a40c5830d07722fda022c00117ee0b5c0e6856700220632000c00117ed00d658f820480032fd4001800112da00d4071401f92da301c1258b9b06b50006001862d000228c42b3801f008a159c01a800302ca05a40c6839101be0804201404584e20a641a98162806b2f1c2b480030c5a0004518801f006a06942b483f1000618b4518816b02da05940b4818b040625c43f3841117822eec664805713aa274410888a9180d00d6138829906a6058a00fc50f056d00062b38bf500060694187825d003e066c0708229009e00d40b082d5027e000411a8ba70089007e0d2816900060c3c12e801f00a20fc402a816d085a016c3f180d90c5a2d3c1bd8281083200c417d85bf0209016e5d3804580820364492896d0c5a0a041ad842713aa274402d80450dee018c08d82a916020c741718bc31176046202dc2fb052d015609f818b02c224944b6862d14621854107890900b60c240f0805517362ebc59c89d11122226407a83db05c6084a02ac04100b224944b6862d1462016c18481e101b62e6c5d78b3913a2173c03680f501922114171818f063a101a028c1a502d2000c12e801f009e06340c5822f0722094c06880c300f9007e0b281cd04510076508889904f1000e5fb8567034a000c0088bef04ba00745f780030022073400f401d8452059400f40038ace000a00dc907144a0eea001c003034a2fbc12e801b032605ac197819b02c203845fa804117ee2ec4483812712da2c5c492832a8037000c48381a517de097458b801d000606940b4816517de097418782271746062c5fb82b706de08bc00d8390803b066c11480e117ea05845d881a30152010400e804f17ed01064238040809f073415b8035031500764b6832a8037241c129801b14660fe4028401b847e241c129836f146606441c884150bb606ac03e801d01c9000e0278bf7034a2fbc12e800303362fd45be8089067208a42878203174e14344b882b7178e) (ReplayFast.packedGroup 6 0x10245d3802080732fd420940078c5a176445b8085174e001c0fd817f131a0c0a01bc02100b22d3c59c80db006e0aca011cbf5007600e40008bf707721f9c3a38b1f08122e9c06480db004e2df44b88021030a0be41818a3303ba18ac1d0834d0a1613ec02481010722008c1d2842f03d20862013cb1f068207fc0ee82e1004d00ee2098bf480732fdc0b881730072126c0008b1f0e8e06345fa8409174e008201cc41317e900de424809301e900be21f8b1f146601f2012cbef0bb222dc3f38849079601ec31082ff05222e84012400797de0bd400380a90e820bea003c983174e2fbc1c482f5015222dc04a800707f6026417d402993060caa00bc565011d005600b828b0029009e47d80c0804b2e5c19f400b82b2002a010ca25046d007e3df81ba803b22dc01a801d0e8e2c7c2ec826b08120164003824305b20a7415986d9003d006e1be81bc801f01e458f801d006a1d1c02c8a2512da003c119842d00360c9c06d882b16fa099200dc8a70e8e0104095882910562bec18c400f80b228944b683dd064e036c5cd861316fa061c0ce8a0d105a070a005c05f022e041c0cb87c30f6900161168004800f22dc1894005839208aa001cbf30006002c02780048007000c0038bf317ee225c1fb84a717ea0b943f3826f0489002e0038bf300062fdc124800e800f001c0058bf2801f001452e808904ed002e5be800517460ef401740078006001c5fb8156800f002c3a38bf3112e00dc003802517ee000c1638565000a0f44046810d001e00a45fa83d70346099c00d400f8006225c3a380250aca2fdc16383d1011a0fdc0028b190c2a01fc18581e906ea26b40e58b8513a2274c14e8bf50e42009c3da818507ca04aa005c00717ee01d4001400792e2001c5f9800b001e2fd2005cbf700060b3c5f98747112e00dc00289070aca2fd45d881a300f20e3c200802102e605c40c5839d04f605ec0058415083620a4020402197ee000c5f98565061607a45be8bf3112e185416982750431001e4b88bf50006057c01b856517e6001c01c80050e422c643ad804b043e22b40358021025d00e600287211762241c5f9861516fa2974044803d06c202b40ba4007800a2ec45fb8003059e00dc4838bf30c2a2e340ae80eb0802002c045804d000d00de5f98bef000a0712014ca13005100be002897114ba2d8a001c00317e50086112800503ca2ec43f08615110e2fdc1b583f108de02ac06583eb030a02fc0e9808108520a4c1f180211349009e03380270f65000e001800500750086150884500dd006e00281e50042035a001cbf5005e001402783d70036000c5fb803903ca025c01b403997ea00bc002804f07ae000c5fb8039005e00140224039852a068c13383950e422c645d8833d06d500de512826880531964078401b805e2fd41eb800517de00a400d402f97ea00140178a5d034600dc2b8821b1316037201bcbf5005e000c0028bf7076200dc0ee834500722df201bc005034600dc1a2803916f900de0028bf707620e7c15e85d7036600e45be402f806e2fd40018bf707620d042b38063012e0e8c080802f112e001458b8a33120e01b418b8bb10fce2f045aa8bbb167a024417e86fd041500de0db8bf4805f001458b8a5d07e5002e58b800a804300144828bb1163218545fb81d907860d840f4846f16fa052a00dc0050346284c0fa80f107e9000e0018a13000a2fd40d183d700d200140d183d704ce284c44b87471632185422b83f314120bac3b98b7d05a5003e00281a307ae25b450988970e8e2c6430a801b079a018403b80db0dfa2df41694003804203145f7800516322fdc2b38bf50346000c1a7897302fa094c51983d1120e0192001cbf5018a2fbc5fb856700060094162847d06960d3400780528043104c5fa400f804a159c3a38005163218545fb800f07c204fc1158229008e02940c18189067604b41f68187030a0c02001c00514ba000a005ca33012211140f94003800a3c9458c8bf50e422ec41b580c5120e0e2c79c82611f12159c7d6825b1b363dcc74c8d85024a0afc082805517822eec0a18e0b04da014c02d80f700ae002c0418ff1028204e40e082b103c60e3411e8167066600840888e6d01ca114c0ca809f1f1e0f040878003015e405c061815b02ee00dc09b8e57005d01960f9843a80af286450b88970e8e001458c8bf7040a0d7c1c98071020206143de87c1009a28cc06389cc80a72df444b8747000a2c6430a8151135602f40298103053a2c0457d806517822d5c12580730c2a2df405e89ab030e015c04d406596fa001452e840f15d602c4212806501e101ce2e1806700e603f2038c703023d01a652f80fb03c9015e44b86fd0ee60d5c06d402597ee284c1b48567004901560028a5d018a2fbc58c861517ea1c845d287e706d600f442380a703f900f60028bf5120e0a7c52e805717762f043f38ba50e422c6401e8a1701aa08cc12e832501c6036c19a85d105d900f65fa8005007a0a7c52e805717762f043f38ba50e42159c4b88b7d163218540c385d100e201a43af8ae302ea0154183406992e202f40028bf7120e2fd414f87210ace0a94179850f04a628cc4a68069014503562b38bf706fa0bcc28781cd0235033e0678aeb0dea099a067c38508b103160e2800597ea00140db40bb978e010c20140af815e02ec08a4003a036))) (q (ReplayFast.packedGroup 5 0x141608001000a2fd4004800d069e002c080802b124a248c49483a117ee28cc017807917ea1f8418f81d10231002e0038009000a00340008bf5163e22b43ad8423016a0d341a78bf70772002c1d08a33174e0c9a005c4bb007e08ec0058390801b00141608bf700022c7c10180050eb600240068bf5115a108c1dc82c303ba2e9c1708326801b03cc002c74700022c7c004800704760044101800506aa2fd43f3800f05e20b840068423028a036c47d80290122094c5fb400f8012001c119801b005900160048007029207340af823117ea08ec000822d0022080c3f38b1f000a2e9c211827b028a036c16688fb0bb62fdc0148033087900360048007047600443a3800f00022fbc5fa88b700122c7c10182e106aa0032008c50f02dd003e0008bef0012001c11d815f08a2080c518874717de176458f894b129e02dc5fa88b70fce09ac04e82cd019a0b7403d81fb004a0bfc310829117762ddc5a6846d01a62bda006cbef0bb228c4166862303f60c0a004c41317e9001e5fb8001000e1d1c5fa80e7163e02842eb87e7108e0024006850f056e2f1c5d3829b0c56054c0918019019d00365fa84128013001c0008bf50e8e0c4c11987e7108e1bf421682a8800f001c5fa841300422fdc1dc82c5082e0abc1d0834f14662fbc31688b7174e00242088367017206144e889d50b9a0cb409d80110635001e5fa8007082600040068bf7077200841628bef07d2143c007400d97ea000400e400797ea0084000874717ee0b14003802117ee0b141da800d17ea004c1a082c906f22fbc0218a33174e095c38d83d90e362fbc31688b7008600d43a381b1086e0d6c503865f1412035c0598aeb03ee2c443d08b010029001e0fc81db010e0dc45198bef06ee2e9c45b862d00122ddc5b880b9000e173400f813b162204a2003cbef000e036a00ac13b030a1b6c125401397ea0f5c1e68050801b00845fa8bf708260ee416d8015002e003400980df069a06341f480ba804300e40108023039a073c1c88bf68047000401c8bf5004e2c7c01081010046044c3a384090fce2e9c17081c7064e2bec5808a1f145e0cd419b402197ee00e45fa802102c200043a38b1f081200bc06d819d16720322017c05907720abc1d0834f00610086010800117ea00e40078bf700021d1c58f8409030a0ee415783a1069e28cc221831f03c2272416e80db1202184c5be802f01e900c65198442804f00e40008bf5004e1d1c58f8409006d00be416882b054e00c2013c0010e8e2e9c4b8802f17ed00860008747163e2fd42048039076a008401d8ba70fce009c068403b859e2fda010c00100722fd420e8747163e) (q (ReplayFast.packedGroup 1 0x42b3841317e900060008bf7000a2fd40038bf505d20012003cbef00ba105a002cbf50342001c11d801117ee00041dc8133061a2fbc06c80ba8003) (ReplayFast.packedGroup 0 0xbf30006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000a090000000a00020000000000000a0084000000850000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000a090000000a00020000000000000a0084000000850000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000a090000000a00020000000000000a0084000000850000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 54, 59, 86, 91, 101, 103, 157, 173, 175, 204, 207, 213, 215, 235, 243] 0x8080000a090000000a00020000000000000a0084000000850000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

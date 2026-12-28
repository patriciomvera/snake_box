import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5d64234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d5254)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc35867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2022043e879) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c234467851)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e460881)) (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1cb)) (.fork (leaf 0x1b21842c857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x16626c49883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1a432863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17627c4d893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf1ddc256)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ca1d436865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12e82c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xb215c2a819) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17e2ec4f89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b61742d853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf7de825a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21e42c857) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x19a2344580d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11a804)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61b43582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0xb215c2a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de33c5788f)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb6d66234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117195) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043c871) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c48851)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbfd782ee)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d8aa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219431825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd9dac248)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xf616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10a16f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfadee25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd7da8248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd0d9a244)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2d81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12689c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf8dea25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x1aa25449815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66851)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xd219c32849) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d197) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca19422825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb4d62234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xed5d3254)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12781e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x10e1dd)) (.fork (leaf 0xf61bc3582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f88f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0xf21642a819) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1a233c668cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043e841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e234467851)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbf57723a)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219431845) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3d877) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1181d9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x108a0f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c63857)) (.fork (leaf 0xda19422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12e8ac)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394568a5)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x124898)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xbe16c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xca18c22825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043f879) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbd5732e4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123896)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10218428821) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xf61bc35863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1941a825)) (.fork (leaf 0x1722644a889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61742d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2d857) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e26c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x103145) (leaf 0xc05792f0)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1b627c4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12581a)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbc5712e0)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x10aa13) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xc21642b819) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x104a07) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd85a9248)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1a433847) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb956b236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf15db256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d81b) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239452865)) (.fork (leaf 0xde19c2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd159b244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf95eb25a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xc21642a819) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1b434865) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c64851)) (.fork (leaf 0xc217c2d81f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11d80a)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742d84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c434831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5563234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xd619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7506a)) (.fork (leaf 0x1a224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3671e838c86d70dac723438d86d6391219ec6bd0d520cf21c5c9c5138228321c4c9c50f6227721c3c9571556256a1c2c6bf0f3e1c4438443738e221c5450643719be213846f9436f90a22a14427436d93f2209c551882486d739041338e4286cb1ab44aa43578e9a1d2c1064351863626721a7c701151e1c0a1a6c85710b228321a5c9fb10922a8c4234349873210f21a3c6d30dbe0a7a1a2c7ab0f090d0e1b289fa86831d14500433f84ce160a146c28d13ed0aa6242848b0552280219ec21b0e7e1a4c347433b936e267a19cc15704ad0cde3548700866b07fc14643238812101410743218d7a0c4218fc009130e27144ee431d90962a84427431b925624b4106431990b621541094317938e2802189c8b906250c5647688e714190c4e45e821286231aa4496868e861f1c2c5468704861b045c08c820e861721344fd4309874e0e8c10543079cc239c2138c271198d0c161388cc4860709c4661430184e2330217fc271197d040e0818be085fb040c5ef42fb82062f7217cc10317b50b8e0818bd884db09b45e942e184da2f4216fc26d179d0b6e1368bcc85b309b45e5426f84de2ed2169c26f17650b461378bb0859709bc5d742c784de2eb2162c29316a50b0e1498b5085830a4c5a742bd85262d3215dc1af16610a161428b2085730a1458f4287850e2c4a14ac287162109ce581829504e62bd215bc29515e1017e4f5805e8553271c3f48954854702742378108853f1c2c5428708853b0ec410542898d461c2213fc9fb0a460bdc1ae427d99b2336c13ac7eb05f227ea138ccbb000232f201bc109006e043a137cba904362eaa136cbc717921aba135cbb7148a2ee20d8cbe317ca06160c289f30d85040e5ea822b17ad03e607c8b7e8017002c5c78b7f0362002c13c8293171e040c5a18b5316ca002c5c88b6d16ed06c65ab8a3b16b1040e5bf8b3914662cea005c29d02060a4c5aa8279168e0a2459b8285164e06c4136826f04e209d4135800b1cde39b455b400b80162b12135c26b15a509d613e8adc84e309d4575426f84e22bea136c26d161506c613f8b1882070a4c13c81af050a0a1c5b48b6b16ae2d645a98b43168a2ce45998b211626040c139826f15e62bd45778ae303622b82081cb0315fa040a14ecb6d16f50a5614a8adf042e2b8214ac26f15c50a4e5a4821d169509e60d78289166906be149829504f209cc1378b05160e2bfc5798af515de2b8c0d78ae0852b0a1c58a4293850a2c8a144c289050e09fc58b4289850a2c92143cb0d00062c3a142cb1b04322c7213fc26d04f22c22136c27104da2be2138c27504e22ba213ac27d04ea2b6a13ec27d04fe39b47358ab484ff002c561427d84d62b4213cc26d04e62bda136c27104da2b9a138c27504e22b6213ac27504f239ac7348ab284f3002c560427584d62b3a139c26d04de2b92136c27104da2b5a138c27104e639a47338ab084e7002c55f427184d62b32137c26d15aa09bc1388e651cc62ab2138c00b157509be1358ac884db09b41378e671cca2aba137c00b157909b6565826b93d62b1a005c9e7157100260048a7d001509a60048a7b0015099e0048a79001509660048a77001508ee0048a730015001e0048a5b001500160028a1d000d08ae0028a1b000d08760028a19000d000e0028a17000d00060008a150005086e0008a13000508660008a110005085e0008a0f0005084e4f689e91411083e4f589e7140d08364f489ed1409082e4f389eb140508264e9800a83db1fdc00341eb8fe2001a0f4c6b9000d079e35b800683c71ad400341d18d66001a0e7c6b1000d07363248006839718fc00341c98c22000a0e3c6090005070e30280068383180c00341bf8bfe001a0dec5fd000d06ce2fc80068363172400141af8b8e000a0cfc0070b8a00120cdc0070b8600120cbc0070b8200120c9c0070b7e00120c7c0070b7a00120c6c0070b7600120bcc0030b7200020bac0030b6e00020b9c0030b6a00020b8c0030b6600020b7c0030b6200020b6c0030b5e00020b5c0090b5a002a0b4c0090b52002a0b3c0090b4e002a0b2c0090b4a002a0b1c0090b46002a0b0c0090b42002a0a0c0090b3e002a09dc0090b36002a09cc599001104ce2cb800882631654004412f8b220022096c5810011048e2bf8008820f15f400441058af60022080c53f001103fe29e800881fb14ec00440db8a6e002206bc30d00090356185800481a30c1c00240cb860a0012061c303000902c61808004815f0bfc00240ad85fa0012055c2fb000902a61638000814f0b1400040a585860002051c2c1000102860ba8004811705cc002408982de0012042c16d000901f60b5800480f705a4002407982ce001203bc165000901d60b1800480e704ec000407181620012037c0ad000901b6055800480d702a40024069814e0012033c0a50009018e051800480c30284002405d80f2001202cc0770009011e03a8004808701c4002403f80de001201ec06d000900ee0358004806f01a4002403580ce0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc062548cf285f7129468042f985f20bec13e8ce285f712a467842f9894a33fa16fc2df05f209f467042f9895233ba16fc4a519f90b6e16d82df04fa337a16fc4a919d90b6e2528cfa84e309c416d836319550b6e2568cb885970c14165836319510b2e2568cb6857b0c0c15e8363194d0af62568cb485730c0415c836319490ae62568cb2856f0adc17d80bd177e0b7a15bc18917d50a5614a82f905b60b2c5de429583122fa20d8c2bd090206c415c8295056e12d2268c04113dd1136709826f1c29056e2a98569134504f610d818b02b604f2157cd7f1b02113415744738432186430a44679182119a230c70f08c109e64fb87ab04f102d6000847280ff086405a809700fd10fe028805300b6102c4fd442d843210b21d3c43f1401002600483a687670ecc4fd42a988fe0aa21c4c00907110cd626884d304990c864fb829106690c4610d8310834f086c19040d58186035426241a593e6069452081a687270e4c088433d925a0cf21b7c36f13f515f63c289f681670874059457b80021f122bcc2591325099e13389d68aef00143fe456b908e27ea077c0ef13dd159e3c389f68ac71e0c4fb431f921e0c7a164c0010591157e00186068abb20bc4fc4559905a27e218ec31d13f5155e42889fa8aab212c4fd4551843604f223ec23b08f9153e10c807e81e703cc4f740eb81d627ba076c0ed13dd03c607889ee805f085c0174177845605da0d5c1ab13e5152e0d289f2834306844f94545834e27ca0d4c1a913e5140628089fe857f086c3474007800e0afa1afc35f13f5150e41289f88a831bb44f9453f904e27e2134c26913b514f641589f886cf0d9c4fd435d86ba27ea29dc9a1140114e64d28a008a6f00244ee4533933a2802297c78913ed14b64d38a008a33268c5004515933e2802168c2190c290b063c289f6850f1e044fb4041808227e42ee89f2817b0b4405e8b9d172a2e4c4f7811e817b0b044f78b6d16e20a1c5ab80bd16b1144e4fb878315261e1a0d1c1a313e51446193832f0415143e50089c90e8a1122063c0c9018e082a285c2b100a20422283cc190e2e306a282c39906460f32276c489041513a610b88030bda174a144c70f0511139e18784550e26084a1b0c8c31196283202cc9fb06ba0d841768059041d13964ff8a6d0a0112d625a8b0087af0f5c71b44e387ae38d2160c2c1171106c60d88b2c8903120459e44e18302061c14e44dd813a0ac412644d5905227e2267c225148e08a2265c7d7115512f6633876918d112ee6bf88bf1b0112de01b820e880f0c24222843c88071c8c0fd8213000a083a1b1cca104d6327a161cc7318ea319c6348c5b14b2314a15dcd2f10ba34c2157c8c5141903a64f780eb146e03a2149c7ab0f0109e632c878084df14b44c689fa84db22ec45b8a0c84d71ebc15789f683831ab438041bd82a6088a0d7c9f9037a0704412410d86c627ea081c2170ba503e60868a31022503de20384031415033669783831a61002e13584b7020609b41428bc504de0b0c15d800b035e09e41498ba517262e9c5ab8b6d01ee2d5c5c98b29019a27ba07bcb31168a03e45ab8b93167203da07ccb5316822d445b38b7701f22e2a15dc2bb16c22db45ba42c396da0b0c5bb8b8d00162e9a25bc18917dd09ae6018c01096e2fc41358bf2896f0a145e082e105fa0b4e0c48bec850b0b4c25b82c1171a0a141618b78896f2e8c1608b8716fe2e845ca8a3f17250b061428b6d16e90a1e1398b5c850b09cc15d8b6284e70b0425b84bb050a0a1c25a8272897706c459744b789022cfa25acafd00b62bfa256ccad000e32ba254cce7000a33a2252ccf513f2129467a832d19ed12964fd880519ed12666da84751b65124670483ef1c150f5e1eb8e330aaa38c21ebc3d71401120e72882691ca50b1672c80091cb50b0e15d8b67058a120413c8b4285770b0c24181b10575120e2408b4083632ca44f7808f165506265f1818917c606c44fb86c917c906264f98be5031227fa240cb39013e2cea23dcd291a7a34fc6978d311a4629bc68c4479843a083a239c2f3064e0b22238ca01087d119e3ea88aa88c31a8c383445d91ee23d450644599be213b46f9445790ba27e20e1c70508aa070c10941fd83fa282a22ac701039e1c12229c07908a30254107444d9afe3604466444b83f60682224ca0113390a761d6829c815f0fdc05783fa888f014c1ae4185830a1b244fb44438402080c105443f936624844d3443393e605fc4f9814b03aa06a2217c25d029608a2216c20300fd109628684870981108e26e84df041d108628385131415107e433886f042501e6126825300f2107612f820e8817262c38044099be225946f944059192233c10943f1862622a2111c2231452089a1f7c50f13fd0fb647f890f1419016e02d85f513f50fae178841507f10f9e03b820e87c7201c1064031806227ba1edce390aea38ea1ebce311c6626e21eac70915021c1a1e5c9f70f4e1d143c343c992ce25b450643c786c227ea1d3c913074d0f1660f8c348787319c1318c688783244447243bd8f9622a21dbc2b102290ed64fb86bf0f150ece3f4898b06950ebe2ad8226875713cc50543a98d8a1a5434743a78f6e27721d2ce1d04b2387a1d1c69504190e866bf840b1b010e766f88df312e625d41094393945e04321c8cd531acd0e3e6df823b1b81)) (q (ReplayFast.packedGroup 6 0x1932369c8a5153a229a33fc9b30cfd1b4605d810e8d9327ec2f7898b0ad51b16207841714151b0e5008745139614ca35ec57302be093a1e5c9f70e8a27dc1e587a715221e0235dc1b10d2e0b641e285068d730a6c07546b79212239235ac08d011e228a078c9ef01da28a407846b3810e097c11446b193ee0b04297865506ad1aae68d8d3f0d4b348c6818d0c869311141a446779a76340c2c745bf889a37ac33b85bf074a1204350c36b09c60e3434a46938ffe200c10642e1811a27ba005c69705c21a84602869d0d26002a350c2b700151a763358bf08d3327fc6e5848b1b991a5e5db81531771113622689fe836306c44f746458c8a27e234ace4f05891a4e14280bc8d23195c2f486068d1f141c5f9468d93e600cc286804982a2068a018c049006200ba345c9fb0616115418c411f972a047c5c941eb83d62572344c0530d0f00cc01746858fca08320f5c1eb12a91a0e045820e8d031c3c350829e8cff248429d463f8c7e15721bcc379041d020e041807e8cfb140c505467b8e1e084a33cc7110e0919de6fb8df906e237946f343079ae63622139cb6d04e506c61838041036119d66868d228ce730643938c1a8ce303bc01f80ea8cd730640ee8c1a8cd335fc20d8d808ccb1a8c4ae81e90e11198e6ec8de685cb173c4f382e48367070435681b28cc330fc623465f822202bc18646539afe10146c0464f82a2131a0e6c8ab039a228a326c7cb0af5192e19583250415192604880b28aab27ec2aa8a9f0615191e60c871d183519166d388f91b5118b666485cf1995136e26d862c8c871f5c4984641808203b215fc691057d06ce0d987088c7f29fc2ac463d8072083a31dc2bf041918e66bb8d8c8c6b01542fb463381b6282a316c4d9141514f66238c5a89ab135454e853c8c5317bc1d946278bae08322eac5d5020506fe29f81bf0ab9189618982130fa622a2311c63505a118862b9815f09b9187e4318861141918763c983b4817f02fc060820a84a7094452482528c37083430881028c3327cc2a58a43035504de3a6860b0c0e0d5a09ac137026a282a30bc6cf03060a1a2b3c2871522159a30ac98b0381184e12e815704ad184636686cb0419183e0c0820a8c1b261438a87048c171b1c362820c8c130c3c38a87110715181e2eb810281370ec405f809a8c0b097c04a82508aaf084c18c87df0aad180e4918925041918063e6857a8bff15bc2ba85328bfb25844b182128bf7189c239425784aa28d412b44ed890e13b2159c2a50566282a2fcc7a10f2215f22fbc033018205f401745f585ea0b222f9c2d5059117c613582ab050d17960d08a4b034510b60ea81d9041d026e04d80810859177632882d08ba70cc4199820a8ba3249c494820c8b9f1f644fc45cd9b1a363c1d08d731aaa357a16bc2d505ae172e47588a28b9327dc35f87930a5d171e4fb86cd0cba0a1a2e2c6e90dae14ba180cdcf1b560c022e1cd851b2d17066ad8d748b2b356c6b745939a6a352a2c8c27d1a3d163e6848d1e894b3424692436386c612922c5cc6d18fd160e6368c848b03100c62b457f9886315a269cc4318b90b8e1718c348313062460844b597ee3042256c189181512a65fb8c0a85ff0bfc2ca8d7085ff0bfc2c98d5c85ff0b6c2c88d4c85b70ae42568d36857309f42548d2084fb09f415c82db05fe334213ec27d1a150ae624882b90b16325a248c4830b063202241c4770b0231ba23bc4030afe3162201c40309a63112201c2e3096a30da171c2d905c6308216cc18905b230320c4c2c703122fe21ebc71d03e6100a1d4c9f70d9a1eac32a8780872f086c494874b0751019623b8064852b163c1cb427384e62e0c14a849117350b1e13982c709062e121d2c3a507ad126624c83d68b7f37bc6fe45bd9bda37f22ddcdef1bf516e66f68dfa8b6f37546f145b59baa37822d9cda3060916c66be8d928b5f35ec6c945ad9afa36422d5cd7b1b2116a66a98d688b4f34ac6a045a59a5a35022d1cd2d1a85168617d8d1484e3322c138459f991a09c22cecc6518ed166e6318c768b33319463c42fd987a313a005c00b18590b860058c2a84e70b841398b5e85c32d6c5b942c59c920b12169ce491c9902f605e8c14856f02f4609400b817a002c60b4285856e2fea05ec59905a60bf417080bd050a2f0a2ccc2b717fd165e15b8bfc858b392c162436b9c7e0daa1ebce2d07ad138e71484e2874b381c1d244999c0a0e92240ce0309010c166d88304860736bc181438f9b5a0e3c24c8db8871f0e3c6e245959ab2164e6a485919a6612b668e84a984fa341a17dccd705f50be666a82f885bf334c16f44a5999e0b6a13ec2ff094a12a4666827d19b912a62548cea894b129467c4271993a09c2165cc9b05950af664c82bc86c7325415c42ff8b160bfc2568c9306c6328a256c4ad1961162e63e858398d6160662a857f9882134e61984b5983a0b8e60482d983122fd2163cb9905290626248818905c60b645dd8b97058d06260c48be689232e04241cb5b16dd06c657781b0860f2bb40d842c5860e0b142418e56858b0b1472f4307860e12442418e5489230b1472e43a5874a386c2488e10874b0e947124481890238642488e0e89030e947114305860a12646de4305871e3722181c303093236ea181c38f1b8d0c0618084991b6d0c061c78dc285f70bec180827d19c9) (q (ReplayFast.packedGroup 6 0x23ac455469190121a4234bc41511921a5a40bc9f3007200ec0d0455980821562408c2f70ae6152a407c2bd18e2320a1cdc39b041520161fb8a7107f10a360ff828c8ffb051c26042bd8c5a0af213ec62d04f90b2e31682ca8b3f18b42cf42718c5a09c215cc62d05711646316859085b718b416d47fb886210dc1fb46978d2e083a3fcc39b0fef0bac16440518192014401747f593fe11fc3f9c50d0a011fc60af84d68483090411a84ce8fdf0ffc03383f68a7728044db853a88f734a423d433b94020cea26fc14f09be131a34acd5f1af216c42cb85b9089a0dac34a838d09c612046fb8de90eb21e046c685cd0fdb12ec6b5466198e60b0c25e866084431594110448b891627fa3b9c5e70ee51cbe60c872f18351fae2f787ab08a91f861e18c708fbb1ccc37a40cd9a5e34c406683788e171c2c384805b04de0d72312c193033618923edc7910f2e28323ecc5e70e261c123eac08701e91f4629184d68f9f09741134649810e1922315c26104b6282a031c09100c511ce31584728f9b27ec1b38a2502191f26697841f1a611f1e04e846907ed18b664882a1191d02f631680bd0f8a303a05ec0bd184d1f1660c8c1b14aa301231dcdf10e7e37ca247c5d10c750576100848f02b91f0e046829b0f8308843dfca57043d1ef64f98041053606aa3ddc8090ba91ee60c3868880db194432a820c80d3076c0eb8a0a80c301a4036806101651ece23480368af71f2c2bd47b18ed61ebe6c48d8b097635ac2ca47a38f4e0a1a2cec58d13fd16662ce859918ce31a462f8a5918a51e8647588e48db7004400b829d05e611941fb45b7818a158a2dacd2f1a6221b44fc44b7853a11a405784b6860b0c142db42df860a16d215ec2bd05bd0ade15b8c268c5b02f461445b78db616da1c7c6db1bbd0bee1c78d851b390be617c862d05f6345a371c2f91a251b0617c8d10871f0e3c37143039b420c0a150c2a113dd155e2ab89fa8d73144410584ed0be51a4636086908d1302dc34445d993de175c2ec86b913e519363ff864c8cff19fc500461d8c3a27da2fcc5f913ed1e7650089b31242267a0bec05102f91d762eb875c8e7f13dc39f479b890e0e6c16a80b489ab13544fc45678ace27da25ac36309691e661cd84008f2b0244087478f938e14b23c5c9b70a311e264e585188f0f1cf428a4785936628023c1c7d713f11e066cf83028eeb17bc38041eb83d6084a3b9c7130e0d1dc60298110818b03144f7476f821e288c08845978b2e16d20bec0b702fa1a1a1bec37d0702282a112c2d905c60f143358c0480c7043c512811280c3018403182248edb36243b5c6e31b360e3a038c9f700420064160856304d62a64048807880df1d0c143406d80da01c4112406980d201bc112467b8e2619ea3a1c7430e820832324c021003e006420e8648870334bc1c08d3086fb34c4697837d0b8727ec15d89f888af34bc5378d308703115c1c089fa8603170c180476993ee1afc3d2852e87c720241f1432d865a27ec40289f880d7088403582268d57316c63842c793de2db4163447b88f61aaa3b3c03903b206b2324c30d0c91107612e841c8e071a8c4c5870315261c1a3b2c63705a11d8e4fb820d06ae196c143467d8a1219f23b0c9fb021a29841e345f385e60e6c2f9475f938e0e9a246c48d0be91d7636084e8868b0d144fb43ab9be237cc22c83aa8eb7106419f454f83ea07e450540998132153a39fc4f5041e25cc39f47598db637723abc65d0cb608323aac08d011e172a085c109146e042a3a9c717061d0f9e0d4804307cd0b7616e820e8ea31434260474f809a0e4a047c08f13dd1bee37d89f68e93000c20a820e877b23ac1de473f8006084a0e8c1d10e0d1cde3e789b311551cd63f3857a8e6314ac4fd472d92120eca12ac9f70d3214bc3a2825184aa28bc128472b828a1ca614d82208c03201c30047278542088237ec26b0f4a1bf2392c6bf06891bd637a89f68dfb027412646fb8f4a171a37bc11913dd1bd63d285c883db1bc401b80af041d06fe2ae81bf03da084a379c9c90a651bc608b8093021d19e63d1867883f7306460d81f303f6083a2a5c46f013a0fda0d1c1a300fa152a042c221010a0892377c11b023a282a376c0d7041d0d4650089c906a10b1e163811e8dd7195436386e98bd6181a342c9fb13160cdc342834a8d3309ac3d28254868b19641a246978456084a322ca6d069116ce2e786930af5165e32285b286031a643228300871f19141c743638d2e165a13ec62d06c506c634b862d036209f469242df8c5a0b7a241c6970362120c64242f98c5a0be22d0c62d0b410ade34b82b6850b1a5c142418983621a5c0c440bd8d2e02f215cc6970c5a06c415c459183621a5c31685908b031a5c0d8858088ef1a5c0d8847685ff06c4316869705fd0b6e0d886970c5a0b6c6a544ad83621a5c25644918d2e06c4248449983621a5c2418c7e85c71a5c0d882e285b31a5c0d882d8858f1a5c0d882c684e71a5c0d8827288071a5c0d8840318b90bf600582fc889b113424c43a5889a0e92240c44d090116de34c85b68b6b1a642da43038c8a0c0a182c6451b4a0c12371c6991ba11b6e34c8dd281e727bc08c803901e505760ae8550864327dc15683208daf082c14e82f507ed010e0d1804303510a4e14989f6851b27dc51e828c8dab0f0c639464d8fca) (ReplayFast.packedGroup 6 0x258e15d8d048f071e0c29f4907920e27ea192c3250cc925864fd8d19057615da4afc0cd043a1f224aec6531b11256631b88b48e430c4c390826c92ab11a43224049853601224a8c469017620ba4a0cd2311410b4e4f988830a9e00e40d042c585a60b12049c0930221241e18c89408c5327ec48b86288d9327ec3f489170d910a3e2c18907051d253613a87e90f8d06fe0e681bf11550f0632c83c092933624181428d93ee0aac14649138f56244a4a2c6e31a4d069601c81a49287362c181490d921a1f224a0c5e70615180e0c085508c03180c300820c82bb06040ae441f883e150a49cc7a503811a864e386a08e371a8c4ab47198e321c6c506493584e612a2493cd27124b34f44374135972a04d45c947b18b821ec2491c2ed07f123be61f8c4709a623ba48fcd791b1916fe2e085951b120bec18185be923b11a404e876e91af031c28541f7983207dc60d48cd8cb62322435cc3f08ee0f0c42344db8242136a2cfc8d7183115ee403857a85f3167c17c427184e20be22d0c59f0b410dae13885a085a70dac16945a990d616a2438c86b1ac921be4358d62856f0adc43840bd817a21c2165cc8905951fe6612886e8fbb1114466470b853e1c2a3d1c7a313ed18960cf86248b6705d40bc85b2859b0b343fc46eb8fba27da2c0c8030dd509f62c0827c923313bc278830c919323ac35b489f8dde1b423a7c1190e9d223e135810880ff020403f485790ae37ca174c2e90591126624c827c90fb23246f847e18b2e363444f4483939a223a156c26b055a0a1a097c12f0fc10af635786fc851f120c15e428d93ee0a3c14641e983d2255a3dbc7b710f9162e1e284d28b0316041e1858a922717a43804307860e0c0a2a2c1a9143e1512439cd3b10e516fe6ec838f0b7d04be4838c70820f04bc0838a0a85070a0c14347a380da1e8a487c9b71401243611580cc920f12f462948f391e609f247fcdf11be60e7427b84f508f120ae234882a91fb0ac408448fb871e37a2479c8c30b151cfe4ba873e91e3348c46a48ef878631c220cc0c505160a1a208cd7f1b02104420c8a0a91c307cc10748df990e0b2a457c62b115d1a5e20d869691b7308c43748d787ae306a46acd3910e5234e15882a291a312a41e248cd811a1412190c2a5000d02e64fb80b90641153e6bf8d8111061064208854e9197295c12748c9913637ca04cc0c70131231e1e28c48918b1eac3ba48c3878a15fa2dacd2f1a6216d44348a0c91831dac6c488b39afe360433486969163343c6914697919e1a5a457c08f099d228e6b988a19a7221cc6af422f845e08c41fb46778cee21ca0f5c1b303d5079e60c8c1b03f608740f344519ae61db21fdc3ff07f60bb422847ef99060af2376c3ff0fde1bb244fc7810b721d646f48df709020e9244ec09d0a1515862b08a0a8ccb0bcc1644491892209f20f5c66503d5226e27a84f7041d1a063d286808dfb09ac3d286fd14ae0274127489381261dba3ddc3930f76042a43dc09d02151eee09c86ee8bc317843dd45938572340a2bbc58f0b250f261e488c70aed0c5618a887a91230c341c9488f8f5a14da446c9f70e8a1da2229c61308a5222e04a88898d8a02ca443c9c10a59187e697861f1a6121fe60284ad10fd22162f68102910719a410788819afe10546c0487f878a1a3c11246779a36343c691867690fb246429b487b87da23923a4c1cd06311c8e6bf8d810cd21d24329413f82aa04fa38ec5750ade0e9a0f3c71d0e46084a0e8c1e703a105760a2815c84ef319c13b8c688aa305142a84879843a084a43bc15902ed1a560a886948b2316442c948759afe10446c0485792d625c4506482592e6084a35dc6c507f5138e1e48576871b138c1c646958ad226cc260405f80b6017a1edc3db0d29089642b8825044916fe1ed85be8c5b215c41286ba8b27351c2c941b190ae209431681b08907209442b84828b53351c2d443919a8e0e420c4c8250311164641288570b21160641288570b0111de412885708ed0bfe6a38857104a18b417f44ad904a12b2248c82510ae124224cc82510ae1262171c82510ae0b8a16cc82505b109ce4128272878b215c1e2440390ae209420142fd90ae0bf2005c857001630f4628436b87b60daa1c6c3db071921ce6a38d4e90e3215c61d486f90ae30e2435cd471aa1219e02d839290cb15a42a985148e730a9c50546a18fd2257a0a3c1470aa118ce0a885530981048615381210f2913160aa855085b7131431981058982041426242b990ae351c41282b90b260b0c16d43a587b60e9435045df8e7218722eac5df0ba9160e2c182bc8f0f28044da87868443052411048638fae206209fc13f0aa12186500878a90bf054411042c39a32115c68d427b98c20b0a13bc27b04ee083a42bcc2f040e30c236acc5318be1b52428c589140113262648a470989213e20e84ce909b011c107484b8f561ac2424c7591bd1202e405880d0419183e0c3860e908f162c13e483d8bda0c2a41dc7df06150ff61fe8a3507fd20e661f83c3188e1aaa418c151106120d624285530c9d20c614d86b2905f29b421e482d88d620ae05d843c905320945bf811f05b104f60a4813c904f27ec295832906b90b1e163882596ae03145ac47e19892316c3f048238bde245c429481b8d82349a327c50d0c9d1cee0a887c28e731ce439d820c9033)))) (q (q (ReplayFast.packedGroup 6 0x2b41f983f512f106e66f88df3092a268c39f4075818a01d402b88d280eb031461f82fd0b12389c500852b0caa196432889ef1b2a0b1c1b180bd1896166423d8075040e1d143bf877d0ef20d5c6298c7b000204f41e18c5f18e6237c17c831b13f226544d08dff0fe614045f88d03131a1b0441c87ef08ca026c1a4820b1aaa0154018827f06ba00bc6f282ed09a210742a081bd0ad212c424f852d1bae37c42ba89c704a635ac1ee8d7f0fc101d623d8c3f05fa0b1c1b180bd1896166432c8d9513de19445448655018a16247138a01009e14ac09e83c30b1a31ec2ce831b06f2314c6b58c5f064a119404d8c730692082c4fc8d0311be355402a8635006200bc1b586c117e2263441c87ef1bfe14042c285870a061e744328dd700ea1624500852b037209fc251842312da021c30580c30d6101d66f2849d10ea220c09682a500e912763f08df110fa128c04a825f010e087c14b80df1111126e04380c28927023c454447b93de013c0e943838ba214521bcca01063617c20e9c3250136062a03ec149044501ee1c1837880eb01ec261807d00ea074a096c14f0982130c278867c80f7022c03d81d2824713c4096812309de0c34059820e87b70f1c056835c85df0bbc26b40b7816e00ba1e7c3570a290c961d68324877f0e442d5437b883a0dec31543b78f72082a1cac79713310b9e33d870c85cb0b1c4c640c385421c9a054c895112e18fa027c3290186013c054829580ae122406388d28487280439e833a8187030c4f741e188ca015c04e82b1018e0452061c04f0936125c244846504860f0c62980a9091616247138a010a56163404d80bf18f613b40c58d0300aa17dc018802f01862fc420e8285017a002c2cd836b03be30fc1118c4b040e317c2248c73138e237c6b586c104ae0b1c4c688390fde078432c85670f55078629584650186340c24480a9017e12746eb84931be211fc6f2849b1b2a266c21e8d5505ca0b9c6ff82950fc227e46bf88751166220c1e883cf10b6055c0bb836903c20e5212bc0e7077d090e2c4804f0916143a0efca010e7a06ee4db879480c31074030820e809f013c4c989ee837315cc1ed404f8b1228040ef89f9134227bc2c48a0103be1cf409e82070b3a1194295809b0376013c02a820b059e107412181b8837704f429580c306ba028c05f818b0416140401884b3095e06ea121c4b3095e088a0ddc41d044506e628081bb0372095a0efc1df0d7d079611b8243044d077e2c6827903be27bc04d852b0eb611942b189ef0b1228043ca89b7027a0a842b4852b096613e40f28435053a0154018802f0186107410f80d9076d07962c481df14021e242c4859d18a627e40ef856313de28043ca89b7027a140c284850d17e20a846ff858708f61e4463d89ab135e1e746eb8e27138e27142da81e48f131124495806d05251d6e280818b000201b414945f1938e11222a5c89911690ede04e83b688f728044f784650bfe28d42b6892b00da17c402b80bb0dde045209ec2010279077e13c8589140224b422489c70bfe086c4f7809b0a56077c280819103160a74051854a83bf158c4f7858914021e544db8e270b3a1e742b489ab043624b42ff8449138e27144d7879113f216d4232899b1aaa161c6ca8dd718f60f0c6298c3f058e0d8c05e8c4b18be31cc46f8d030d8214ac3f98bf1131a20e43f78d0d08f621bc17e859b05f216941c88d6b1aee16c42cb8dff0542128428184b30a1237c427c875b086a0a7402a80310186107410f8087041e055c0bb81df082236343c087590b761134162838d090237dc6f483db1bc91d6e284856313de16245008795136e389c2ce879d1356086c49685ff0892271c4e289af0f2227e42da85870a561fcc5f88dff054231ec6eb8c5303c90f6e17b87f08167021c05943bf81ca087a1b6c20b088604f20f2c465133635ac2a580a305ee02fc6f2843d08b6113c6aa8d03078630fc1638363017a312c62f8c7311be1b044c688390fde343423d886f05fa166c1b585a5072235dc2d889f91b2a173c1f784a10a0612cc2578df10c56087c1ed808f01ba23544548d230eb6346c33e82b306da001c2ed81e5077d1676500850f125a24ac2ce806d07950efe4598d950b2e16e422682c5071a12046fb8de90eb21e046c68d7710de35541dc83bf1059091e50087450f1108e612382390445268e12f8222933323dc4cc478b94021cf43c548a38ed6228c6c449a18b0225b41ab47e19a1a11ec694886f0b4635dc2d485b10fc11c9e3df8726933f05fc3fa499b87720efc16a80bf08791d7e500875e933326bc13449978112087a3f9c17f0fe5062e0c8818a932b0fbc280463f8c7e27e24c9c0570562260223ec11d08f921b66ff84808f4721b450647438e861e8a030c08700c10f3e1e783d106b9264615080ea8d57311c35587ee931b12d446d850692f70c6c39a40c38156030c1b44063822e018a34fc25d12f50afe34f82be930311bc43d418b8316082a4bdc14f044525e620e825292e31cf43c9856292db24ac32647958a322aac28a45b7822e1e520f6c0bb0562027423481ec8ac7158c544852e85170a2c2db496b9402248428742cb98e20b2a493c6c1124d01ae035820e928335cc687894088b7110422d882e84df09bc4ff496993de2db441449679a7a16a24b2cd550b2912f642384bd10d5) (ReplayFast.packedGroup 6 0x27ec68c82bb11e10b9e35f82e68e5f016c1a146738e5e19ca3f2c39910951f3e47688e706e515462ba856f0a7107962a8814503c90ce612e83388d73053c3e7407780ee06b22d9c92b0fca16ca2f2c5690aa61e522aec79305c20882174c2cf05d1156616787f6898b023411086b88287050c26243ef8ab215741f785e48baf1eac13582a280df1e9403740ad8bae02b23c3ca0112421e1a389c5690aa61e52303c16d07c6181a196c32d0c0e27e22f1c5e30e260c3a38dc9750e352136045884c8c6318c445e88b48ce719cc43c81fa88db11b437748a592321bba44bc31b037905f6199817c8a53147c2948a0a828f082c2768146912b07540a681ac912724ec6f2436f93f6245c1b740eb914a023c075488b817603c2363c6c713f10936465824c8a9b081c2a646c78d8e27dc2c689fe8a9b153429947838bda0eca363c80d0cba2322303c6c70c0d02e64fb8a5101711cb62f7898b066d0a0615082810af90e264c383888a8324442a043fb88ca0fea1c4c91b071113be13084ef067d1bce13a892b0af509fe3c1827e8c5b0b1c37942258c5a08944f9415b8aa6056c5004359841a17a430d42e388ea0d641a542b78e5a27ea147c2b7183202f41428bf317e2294c60d40c7851e031a097c2e3025d22260c7890690ff05d44bd47e192121f820f0c9c703c1062e0c589fa8b3b16744ff48778a4a267a3f9c7f313fd1ee64b889f689072624241453184de14c2330c9a7140118d63658660872b25fc1ca413d891204f2195c32b0c6901fe101807e865f0cbc3dc478f8f1e2802435ca01138e2672434c01d003207ea42fc023003e07ea42ec57307f1215e158883890970c8c1fe4683898e1a0c0d443ed93f60d341f6831c807b0d9c01e835c907302743d945e58bca27ca0e9c1d31401209e3d783028de721fc37943cf879e2802411c9fb0686289c1b347958f2a28023fec84b13ed1fbe2c689f68eb70ca43ad47e188ea02ec41747dd84ba07540bb47a382a215943df885e8f1305fc4f9468380861a0a3c1c32913f51d6e222882c8e7f081c39e842e8e5326cc28a427f93f6119413f472783061b3c4fb46f3980a27cc5f8850711a11b5e4c5882288c70474231810e8d1b032c20046618e960c422e4c9f70e7a172230ccd8b0ed517de1ba862a8be301741c14085811e02120d2c1a5041d174602d856a876f14441db45b58a1a1ff2049c1170125167629587f28b0727dc30882788ac71e7c3d6826c8a8b0a6c20e80610296088a212c1510849150640087a08a13311c36a8c610cc1137635786ad0499134602d85ef04fd12ce4f9850d02a210b40bf844e896323e44fc44af8846100e107841d10ed04be1638363181e236c6248403025e031a240c5730136057436b43a589020e92251c5890891127e04d815d0ba507664f981d90072186224ec09b06d90a3e23b828e8937045c449449998a6126224ac8571be111ee48b862f1169025e04b88fc889f15144f943f581020f721f9cb7f023e12b21f2c47f0846193a1e8c6510acd0db6276836c878b340c4b0438393f60d7c53583428693113c4f741fb83f627cc283429582ae1372129ca010e8a1bca0f0c575013a02ba0e9c7450a6506f650089c70a65012602489f2837327cc14d868c831721644c2830a81cf2db44f78b7f023e21aa063c2c706c6303c46d84a9078a23bc61f84770786160a017c329005d02b64fc897d0f0500be2c4802f03bd015650089b30705013e1ab85fe805f00bc02b804f00aa0c94469813d018d0156243829480a32004464402f805e27ba018c55b067d00be4fc8589037a122c2878489090e02fc50080ad0aea119404d84ed0316085c02a8031005e014410383571342039c41340518b1a01442b387aa815b16240de848b0a1e163463d83c3187e0bf4629859b08fe37942448487017e389c500804f0a561124103874b0e9a119404d84ed0316340c10b8055006218d41b5820d015a0b1c5f8896d1bfe0e9c2968d6b06c626344138dd70ad202f462686d5107209d4176869f11be1fbc2bd820f11061f743718d95043a35540dc87e0837b27e40de804f0a56074c27241bd8b1216742c6813d00a22804027852b037a07842ba8aab064a119404d81d3017e082c10b8055006200bc12983571342039c1ae42538ace1eaa0f0c1bd0a06162409e85851402013c29581e10e9a0c94232809b03a602fc105821700aa00c40178357063625b4296876106ba15a42c382ed0d3e0dec030820f14520a5c06f888a81cf09d4176857b083a094c04a83e5041e10f40a780e501ce08a20f0c58d00a2159c3d541bd8b1a014410385670f5501d643487a280b31a7c030405180ea121c14a8075091616242878c53187e0bf41e1859b0912121c0628a010a56195454486590ca227bc6ca858d058e31ec1b180bd1896317c63988df05f2015c23582b1013607841a484ed031627e468181170232355431a8051015a1b0443e8bf109a203846b5898d087a20e43f78dff037a081c4d0861300b106f6245858908fe340c6f28e271402112428a88650f3a27146eb81bd0fc20f446bf43dd82a21ca21b4c0d901be053c10f41bd8b1228044d7847f1a0627e42c68de51c4e14ac413836912da217430586b10f2206f43f08d81055e225c44a89770a8506f66f8887d092a126a056ca0106f2081c4d0876106ba)) (q (ReplayFast.packedGroup 6 0x9c17084451321046e4f782e1088a2642084c217004e00ac0c389f3032a06440c2811b01fe34646aa8bf1005211a46ff8a0104f204242ef817302ea1d8c04e888e821327dc500827913de0e4c08c87951356262c63d8793187e0a144768c470a0e30145b684a911d215fc28488df01ce343c4cd8d2310de375c31685a306be047c5bf87910f2e389c6b5809d1aee04242d8826b050e0c7c3ec865b0c3e22cc1a888d51b1a314c6af82df078616442df411b93de0b84222899081ff065463d89f7030e27cc3c98c3f03222fc414288ed188e141c6028b6d095223a40c2827901ce343c181857f0a12237c4cd862d0b460d7c27e89ef005600a4016821709f213fc6ff827908de0e4c08b85e51a1e346c69186770dc635546eb89b104f2389c1e383db07260c3408c811b029e137c43e84c71bca03fc2dc83a51bee37a43ac85870b990c0e6aa8dd7032a31ec0c38bf1050a27cc0c888ed0afe27dc3c98c3f0a12237c3168c470a0e30145b684a911d2168c0c2827901ce343c4cd835f13de047c5bf8e27005600a410b8457124a26646b585d708de024c6bb82870cb637fc4c5828907260d443ec811918a6194c43e89b5078636340d888d51abe35cc6c483030eb216ec1d28df71bd2379421b8810933306544fb8217133227e24dcc48b037926d66b585d71aee1f642d888b31b1a0b7a4d8cd0f1a3619dc6918d5f0dc635e42d882df1b1a363c4d6c4bb1ad635ca2e6c9f704f2047c5bf8c7b0cee357c6bc85cd0bbe12ec0ba865b1b1a01bc1e1830318a6164c3d745cd9abe35ac2e68d73060616142088d88933323342ef40c38f26030a030c021003e0064150879300c227ba4cbcd0d1331015e02d8056907b0a6c0a8850d0f9305fc3b3468181161f2410746338d7e1a02252cd0f09491876286863286cb27241b2439f93ee1cf430e439b873e0e6a050c0a1132d1fc64fd898b10791c9e29287f0830b06144f98726935327cc28680428f93213401d81108b871f244fc40cd819a170a1afc96706be16a24cec2c711da2fca461cc05133919ce33988c292af2494437835f8586348a086c10d14d20d7a412c46b0e9d0a8e02982a28c47188c1bc477182b2135a225c9f30a1a112a064c0c90ee115862ad85608f8b11fc26446bd89161672310c09d0c42295c35e4283840e09ac141473392ae1c6c41242c7858e236c3fc87c509511bd639986f4934f1c5c0aa81769203211c0fd88c291d3162c1e1880e8f87236c34e813a896b240447488e4851b230c34e84b482f705ec14647218aca1f0a321c97d0c85015e02b8700815b02b44fc471991761c6439049138d9a244a1bfc37b06fe10724d2c9f70d7e0b0437087088bef237c488437b8bee0dea1b0c3610cf5111e4fd8511088e082a4d1c4a91185214e4c587e910a50ebe505862b075d26863a28286933f179402c413b8276236c3fc87c5126926763c48c0f0ff223b45f98934931b0d8c4638bf30a0d18b617e862c90e3134c2bf85990daa26320c4c789031121be69f886e8dc734fc43845a99a7e16a22d1c6e30b45266e3718d288d831b042d149998d8234a2147c28f1895225e1478c4c80170a3c00540bd817a312a2bfc0bd1899134e05e800a844b089426944b5844a15fa1b1c22518910b1e16384b484e70b1c1b1413b84e612d2018c13b0061078e24581e28bbf225c500406f80de27da1acc5df13ed04be0368358818f04bc06348cd900223323c6c6bf0f3e1e443c646cf8d9e27fa4cac58d13ed232e4658a008e531ca4500455d85421572277c55b09dd22260ba80548c0f05bc30347838f0627ea43fc18d111114860b8887e876309bc29040138762004a2a6c48b0a990a06062828085c709bc171487790ee27fa4c9c80111d60f0235bc8010d6d18b62cc862c931b237c138462d8c5a09c2425cc530786166a3c4c27306c5154e62983c31095153e2b485530cc107c6017878883df153c0f781f10821261e49085508e5b09bc292870089331b2c3d5872c88ef11dc24c43c5878a27e20f1c47f0552078c35043978d520e5a25ec98b0fb20a241094499897a1262395c08d0e552616544865100da1844396497f8142088a1f7c63f07dd25ee49d86828f5f17043d741478c1e051a4bcc96d0419234e02b88d292e30bb406583f892770344260488b8b12077a155c26b0556159a3ebc7d713f121ce32c85408c8b11943224861832606343d286ad05cd1b3e286817f09c9163e44589ee8aaf162450043778d9e139218ec9fb06ee0d9a04cc8d510e60b0c2c7401593f60c6418e898b0bce155a009c01500260262217c29b085d090e50082431556218248dc31b14012466234810e9223168c68186c0920f0ddc2fb40f5823200e407a48fd81461f1a453c8a9114e173c34a48f98b1a27da478c74d0bb91f5608b87d491df27dc1ab8582864f27ec179832706b923b6602850711a118b628488de8a8f15d42a3853288f722f423d452180b60d6c1a5451b8a36148450545a58c5a15fa2a4c48b0aea1524330433f8ada0cfa2d1c5a30b4a0b0c69348e7847e091408446d78fd21b5a254c2c7095107760ee870c87ff02ac06583fe91a3303c46d47258e4a27da465c921037923262b2869e81d722ac25880ea82cb0ca44ff403182ca18ac01846d38da627e243cc2a7113d0ed64fb87ab0769212e62f8c728fef) (q (ReplayFast.packedGroup 6 0x175a2edc6c7063506ee50081ba8abf176c2af49678a2e22924b1c4ed0c1e050a494cd551251231e04e846f118d257e45b8673114516a61a283910b2e16e422682c5071a23cc2d488488ce7162c29b82770ce5242e47d85bd089a242c162495d91e60e32004c9c50011242e1c6866391e621b4485866292af1e044a0c84911e524a631c859b116e2502485c4091bad002e147800a8807225c00541e983d2225a00fc14f003e006c211840280f70d7403d42778b1613e413b433982ae0ce41268207130d120e485848291db105420e45a98f0218e42cd88b711d9134e62983c309a511de68c89fb116211da1dec4a5077909ee13d87ed0b5107760ee8700924f0dc46f286628e3f1184540828882c30c4c38f816091db12941de8d7288ef0dec4b18098878f23544b188ec836330fc1e340c7818e11dc68781b08807006c00f84028e8f28040b787468a7709cc29d883a83d3230c3c481e890db37e443648f39bee21b2371cd0f133511366ff844c8b5f259c2d745a98b5216ba1c8c3910b5d16ae4b385aa8b5b259c2d6427b8b5216b2132c26504f5026604c86e291db02646b048d591aa35821e3c927078d221e4768a0087df0fbc4f7402d924e00b20eac15703a91bae4798a008caf221c50045d19012195a146c6eb13ed059e14685a48063059c018410d821a27ea007c00f0ba1249e0c4898c8eb30be43ac41fd91be18b43ac41f79832306c0fb81fc922b056437e43618e221c541b04189831220ea22bc45713e519ae02d80f8824b35ac1d0863882430eac09082a7024a043a016c02d0cd60892480ca01120214ca0a5c1570295241e50089c7124226cc330490195521462265c9b309951f7617b803c8c8f217c323895e8c0b0c6436b43079ad60e84183414b82961f72229c01900421814524845291e71d34299486f8a160db228bc5170982131c06884eb041d07560a881d510dd12de1268157096d23b61ab83788807008c38b840285df108c177820e844b30fc5f8822511d9098e131880e91db0f0c40741279ae613e445041259be237cc22c887d09e60494093486f89ee21ba3fac7f513fd23a613784e489cf016c27347f58a461fd2277c41309dd1d1e0b9874706a1236e3d6879f055d221e4d5888682132494084858b09f209dc4074127824e282a46bc26b00ad18866028620918f20141768078916f30fc334888104c62402447c915090518864f98bf10a0e268a2b7c6211abd11262ba856f089122264c5833712f121d64c586ad069d21be12e8176909721d41d547199bb61c62347c373053d0f1e03d83c70d1e08922c8cd1913f6164415c43658636262c1b247b58d5a262c2f787b5069d20ee139899c904b28044e585188dab225c36a464b8c96119421e47f99aaa1a9224dc46909351ba65bf811f04490bfe68182fe8a7714ec16346578cae1ba23fbcde510911f0e2ca82fa8d3b077c2c489fe8b6b02ec412453b8d3a23421dccd730a7622820c4c13b0d3a0622184c3b9077616d418447af8b7a1bd41b88de48c0f376430347599a3227ec2d389630d811ca64fc8d030e510bee6c482fa8b77303c3fc438f871e16ea38cc38f1bd51bd63ac85ba8c0f1d646f545d79af2363a2d7cd770b5d166e6bb8d8e89a7134c2cd42fd85fa166a2ccc4d30b31002e0058598889b389c226438d9c4e0e32048c0630121079610081e48227044c5004161916e1c62018c1610061174600885d686ff12144dc4363920e0dfa0bdc17b13ed0a9637a89f6844b099411242998cba181a132c2c706c502462db809108ea1742094c1d705320a9409482648097012c07c47a788be14a20c4c18911b51dae1c885ac8c4327e468186208e5334343fb8d5e8dd719643d385668d7306d40d646ab8016212a352cd0313f227ec68c82bb124d19de5b683f28af325dc2bc46738ce6211a310cd0d0fed187e158862085cf1a8c17345bf8b7e27ea2ebc09d08d2235a2e6c95d0ed516fe18c883b042516c66bf8d8109f214ec34b44df9a3227ec4a284de8b23258c2c8426398d2098c633458b80460084066453b831a063c2e145378336067c2e144f98032006c06644df924a258c1a2445793fe149423f86ce888f0f142ca43db9402271c29d426584ca001a1e3c58b00f50ef604c8d5e83d3303c3e141cf839e07a21d2c73d14010dee46a86e286bf251408443459a1a0d121aec8c70b150d164cd895682270c6c28740918122045c08941ab835602ec4f74303922a14da0d5c9f3006a00fc0d581a1149a27fa01fc03b008e0e4a01ac035007e0e4a170c9f30416183c0dc4077829601da0cac5890019064662983c311e5046e36a85090dd630fa084c6a510dd03fe1e186aa8153141c463850718f600b43758c5318b601ee1e1880e805b30fc47440278f5e1daa006c195030a009c006834513de14bc1358029005711a443d400d93f206544fb8a01042e0d5c015846f0022003c006892b12da15ec13a84fd088d00ae0ca89f71402085c4fd835712d9009e0ca89f71402061c4f9802b0052009c016821705421e4c4f780ff040e0d5c3bc811b13f2201c3e587a10b0a11d408486f312da0d741a1851d0a4e0dec267808f010e1d541de85690d7201ec0544109940225b44fd40ff832a27bc0148217030a03fc50082790e522224494876304d611a443d40ff93de04244fd80ff0056) (ReplayFast.packedGroup 6 0xa6c39d809d00b2088c1ee8119011e04544538231020208ba0ecc1510536110c02c8223028e0464116811481a3034418641a391e2160a03bc9ef0b0a054404d80130536143404e84690176280413587ab0de220e448c820f00b21074103821f01b201dc4f784870b0e034203bc60f00ee06b437e808b0aea153432741958bba160a0c3c6e70a7d05360a8829b0a1a183c17081ad0d7e07cc18740fb81aa27bc0a8829b0026107410f8087041e0164100820700b603ec11e89f902a227bc14d821f011e026c39d850d013a11a4475814d065e0edc276829d0db60bcc08088a6829b05444f7809b0a1a02ec15b814d13f6262c2c689ef053610a412b894d0696237430b8567034505360a683ad11fa10920a6c20b006603c2080c8bf080103564f7829b017600e408c842b01d90346286814d0f2a15a44b384c68183193c0a8829b0faa145c45280f08163054439040a1830e0304343404f809e1624500404f93de1a7414d817f01aa013c2b481a501a202840278569034a1c7414a80a1016227bc0278569034a1c74229843703da065405889ef086e040438e81ed009e15a400e89f910c621cc20a83fb13f506561078195005e27ec43989f881a3004c06881510a1a1c4c41884b3085a00044fc87c9035a1d341ab802f109e034c06c860b13f6174448e4195853605fc0ec404f81aa10dc027869d13de026c21c829b02a214342c4836d09da1f243ce85590329013e34e89ef053605fc009804f02a2143452b821f0f9227e4043820f0966225401780d301b227ec439891c834b081c1028794832b081c02c411382a2087a080c69d13de0a6c04687a281af0a6c0bf8433034902862c481d3091602844fc86cf10e61cc2050c46913de02ec2c481d309161d144e485190ad22404286869d02a213042e7817f05361d9c32789330936083c2598895014200bc3a3892b011e03644fc89fb0eae1dbc47588010f42027c1f7883305a20a6408940d593de05f2058c9f901aa02c4102820700a2233432e85de81ab02c4103837f0402080c2e9859d13f503464f7869d0536004c0a8850d06da1f24040884e816302c42c48a0101a2271c027854f02b61d342ed40d18fd2280446586c70e961d3430089f8816327bc4fd832b065224342ce404f93de1a7414d801302a214343e48058802710c4009890d032a27bc1998487091202fc343805b0fde1fe44fd850d02a20a6c01981ad090a28040dc8217091627e42c282531326227404e86bf0e2e262c187870704d61abc087824d0aea15b42b8804f0a9e1bbc08085b3097d004e0688a0101aa27e43f780d1140224cc389874b0a1a25b435b835708d2085c00984c90162035c21b83fc81ab27ec23282ed13de026c2868151065203541b38343104609bc28e852700b608dc30784e10ab108de23282ed13de026c2c487ef0b0a0ca421d84370ab21a240a889ef03be1c844fc88eb000a143414d8443028e082c357821b046e0e5435f834f0e0e09ac3d587ad06c2118c45788a6846f008428689ef053627e4024847d008217943a683e3046e0c6c495865d0c3508de2b48023003a153c3c7857507fe1bb4264401393de27e43f780d1140224cc389874b040e077c47585690536173c05582cf01961ad4267801313de0a6c3f780d1140224cc0ef8713040e27e447585690b9e1ad426782cf0e9a1d2c2ad850d124e183c0a38241045a08dc2c3893b07c627bc2c2892b09ca22dc218851d113d24ee3c7846512e1004e4fd85b30d6e11a4009809d07f208dc0a349338a1a054449d864e924f026c4f7490d93de026c27647f98652065434445af987e257a2d5cb7f023e0622210c9f300d21082009c0810025049e0928126874327e44fd82bb1a32340c6b5881b0b5616bc1d087f8916f189c0978041009120d6267821f0ad2081c28c46738b1a27fa004c9890011073661f81cc8843108422741bf93f225f40df46278c4e04ba0e6c8a10ce6261a042c90d019a22f40e688a90ad20212181c98f139e0c0a0e9ca011392074a414c30d009a0e4a0fec50903f901ce150829b00e5125609d8c050a0e1252039c76913e500a60398029053918660ff8058875718641d58964891b0cc4246474993f21d2431f47bd805e30121a4c11900720a6c07980f106921ad2273c04113e60a6c27387bc8b3727dc3cb876884c7340c68c8d6b1aaa1a941c885970b721134162838d11e621243c082630b3503be043811701dd01264f9850d0091187608f882916fe06c434e44479ad61db430c88b7088d0226044897e81a320d4068861c8d3b25e434e89f6924b16244ff486d91e6249c43642838506018a47fc8b1133506363a78df311fe21f4499818c85870d7c16189249337340c04c47b381761eca273ca4d0341064e4bc89f7111627fa0c6c193031a045c031839304d6139a4ccc1250b352576226895d0589264602d802a8b3719d46b5859a931b25e42e44987877a340a403c8070f011d4e0d6805b0ea525ee0a881a08d6f23ac3ab86b692f316344ff491f811606822cdc807031e049a231c09d08c5049e6b58d550c72166c09388b2908b211430a48079aaa0d1433a83b99aaa18e42cd83b90ca5125649a807a88fb14340a8897b0c9d06fe4fc88eb100e1f2c0df437586ea11f2228c09311ae1bc21d5cd6b0742114211dc49504760eaa2ebc91f135a))))) (q (q (q (ReplayFast.packedGroup 6 0x942c488f90e8a27244804025802a1a74006803713e616142c68589027a10e404d858713ee1d14155828d001e02ec234809d053a0db4276891d08c605140128559061a1c4c0a7812d047223f2012c00d002a23e43a289c912121b0c12387e90bb618dc2a58764802b1624500400d801a19642c689f6801b162405c8015140219741ab800d11c627e43e585208043280418d878e801b11a405c80150efa1dec32e81c911ba031400688570dee16d41c989f900b61a12006c015018210ac06284690cba00542c48a0106ae00040898c050b0a026c1e18c3f0efa1dec01a8439013a35ac0e488d9001a008444080250b0e15cc21182f107d6051442e873708261034065867d0f89009600a877f18f600dc5f88b7f027627cc142857f0236237c4b480a90b320be42d18d550a0e28043a281910dc60b0c1c88639023e314c5b680c70b1622846b98949060a3794055400d94020d5c0008745040e10740128569001a192420d88ab0f9627e2006c20f013e094435781550416003421f80b70726037c06c884e81ab0d5c50040c1924a0e92055cd5513e6141c5f880f4813f15d418d854e804b107434f807d041e0c341058093004a03c201ac015040e1114428858d13ee1cf4464808d0aca00d419185050c920b7200ac14d002a00dc06089f911ba03144f986590cba1bdc42b88390b6a11a413583930d7e016c3424035818a11140468671052227dc32c86f701e211a401a4015886e02ac060843913f2027c01b89f30b12280406a827501d2040c00085f505d60c9455585e50f3a06ec0b585e511c623743ab860b057e27ec4c583110d5200544ad8153043a226c261416b93ee0a4430c4103818a026c0a6803713e6196423486bf013a03042c4865d00aa03a405580d504ea28042c2843913f2027c55585e5037607842bd841d0eae01f418886a90416054c00681030982130c21f8503024609ac2c3889e81d3035413a85891402030404d843913f2027c47180c5006e27cc24584ed0a2a219419d857b001a053410489af0eae182c4e2865908d202740f086a9083a040c02d843f00a6062c3cf83ec81ab1624500809f0aea271c3e340ab8156028c053809f0aea1f1c4e38556815700dc4f9809f0aea053432c85e501aa25e42c4879314021da42e4826b00560274234842b086e02ac03c8211042a110c01280e881ab10dc04f8589013610e42ba88e311ba03142c6843113ee196404e80d50156107403e820b0206016c02989fb131625342b5414d8b1a27da089c09d0a161272081c093016e04441b4820e815702ac34640d594020034105807d03c21072060c65b017102be1d6855880fb080403e4073852201ca04fc589013e14cc500865b0cba0c6a04fc58d13ed01de2e08826809f19d40e64037802616344fb4013802616245004013911627bc14d842b0b1202bc2b489b30026030420e8037010e044a01bc88b13de162405789b3002615a403b843700fe054414d80370b0a161c215858d0a1a02ec21c804f00b2083c1038201013e121c27680330d0e016c0a640d184be021c41a40c1807204642c7409f8ad227bc14d80bb0d2a1a0c06085cf0ace171402088d911c614fa01bc589006e26cc057403793de10dc445807f0c1e27e44758151053613fc0c285850862161c215858d0a1a02ec06a809f0026034432e880911ca19b40a28037040e05ac088805b0c82040a01bc15113de02ec06a809f0b8e1794135864f006e1b442db896681a3004c4f7843700fe183c000815109fe06142c284310b0e163428685890176035404f835704f2179426080a301a205cc49683790a8e1f1a068c76304d600dc36885b701a105ae08c811d061a016442783af0ad2023c27582d7099105a646686c7022905160b5816910f104fe26d8422822b25b444341018342205c2f840fb93f6148c3ee40f58b261f0c48540d581aa162405740b58ae62452057c9f9140211a44f7809b016a077c3ca81a501f61d343a5829b013a02ec1f18755015e25b4495873513f614b41db86f30aea05141fc87c7100a08a4214881901ea23b2057ca0108d227bc04d80b503be1e540d280fb0eaa1d343a5829b013a02ec1ab87570c22085c1058145045202bc05d8348815f1074009875f0e3a02bc21483990bb220642748415124627ea07dc74d0e96183c4f7829b01761f5c4fc801307c61f2c2868151116e20c41ab82170416051c486813f07ce0c344338298816b27bc5008001034a1e543a5874d06ae03ec047808d020200043088757075a10e42e789f907c6121c16480b504ea27ec3f8881d09d104062e589f881f700044f7829b017610e439e874b0e9a1cfc1ab87570c2203ec14d809d08d202ec22280f50646192410782cd05d615243cc40fb81e627bc14d8469109e0eb44fc801305d623ac1f185e109961e8434b88ad07f9035623489ef0176162450084390ad202744d9850d136e0a6c2c68013013605442c280770202016c4f78589140226cc4db81510136004c2c6829b013a15a405d80d500b210741038201043e023c043820f01f627e447581150066036422189190002065208ac9ef009e054414d850d029a121c212864f0b9e022c0d086bf0ace171429788e3030d040605084ed0d2a076400083ad13f2028c4758101040e295c10f808f010e068c43d8393056a0464068410182a2) (ReplayFast.packedGroup 6 0xa0e23488530aaa02ec02389f305360544286832f0506087c3278933098203a4040820f0416022c05381a101ca1f821cfc0bb08d210f40d580e5123e083a10cc3170f16241c4f789ff030a1afc30881b9009227cc10c816b09da287c0a88569024a02e21cbc0b9072b021c10f438d93f61b244f7898b0aaa016c01542698a3205ac0c387770c362084134438b93f6262c3f4826b0d9227bc2b5805b00550e266eb86070f5e21b407a429593160a52027cd6b009e19d46b987b10b5e1db42d88576809f30fc03d804e84ef09dc24840b78a0e02da1c3cd6b110618e21c1c6c50c910dee3c2816a86f30d143b5421f82a20a6c3df83dc824b021c10f40899ad604941dc4085822e018c46b8392809734c440a8084803b007415880bb061a012a042cd3110260212035c08900d50da61c887ed0ed50d9e1e1884686c327cc0bf80b886b320f44f743579ad627ec1e283c71ae60eaa1a7c26b0cd50afe4fb86bf0e8227dc3d282be869717bc3d5830e82c735ac68c84df13320e440b1434993fe16244bc89f703bd0bae4bc89f70f5601b41754161862605842f3885b0abd0d0e602853a828b1bd40a2433d97e212a207fcc5301fd0cee29e833a83d71ab40f5433b901e19cc63d4283850620c2199c2ed0bfe201210fc25f043d07660d381d90a310c864e8895884c33794130425b84b60c82196cd191a060e844cc81638b2e058a191c5b904c10c7e499820e82c716e40b14261928203d2121c37b0cea00bc68c416392ae03d20a2c8f301e905060b18141028903060608925048503d613080f508990c6e189840507f10c4624089ee8607197c4f740d781ae27ca178c98d14010bbe3d48302805b00b40d841e3890a078c50042eb92f20d62050c33301410b9e1d6848c84a725e412942dd837621aa16bc9790f722802152c97905490b462f5898b0d9a1eac22a83170fd211ec4fc88030c090b3648b878313f10b160e98747041206ec03642bf8d4e1da415bc6e1053d0aae42088430e010a562f388608523095c2c6842513ee0d040ad428d8a1218b42fb4051801a0142145cbf1092906c660284ad0361098616280f50719054e0a98a0081330264500405d80ba2802076c0ed1401004e0098a008197032c500416982d22802055c0ab140102a60548a00822b0454500425793922802004c0091401094e1cf8a0084a30e5c500424f91de2802120c8a7140108f63798a0084731ff450042378e7e2802118c635140108be1ca8a00845b25b450042298d422802111c695140108564468a008423123c500420987962802102c6b1140107e63048a00826f04dc50041f5870e28020f6c33d140107861c58a0083b3270c50041c9938228020ddc92b1401069e4d58a00834726bc500419f938a28020cdc74d140106564908a00831724b450041878e9628020b9c2730aa602f434e8c3e82d728043a6879482cb17043d885d71292242c3038de50f5e0dc44ae4157929e134438041538206017404cc6bf0ffa0a4c0a9806c80bb1d2c0368357042e17a448981030d7e1ff415089ff065a1eac18786d90dc22fc43a2873d078631ec6298c3f0c42211c0ab8dd7107614f44078c050daa237c37184a904e621c42d187170d5e081c38f85e301ea27bc4fc8d0301da1a4423284a50132346c04d8d9504f6131427685971aaa261c2eb878102ca040c63d87450e7a0f0c61f86bf0f5620ec629853d101e301436a88df0dc6129404c85d70f0209ec2cb82070bc627fc07a89ef000a066c29b839d0aee01743d88059109e242c5238087095e37920b2c213043a05941b8887d1bca13e448585770f6105960818c7b180a20ec3a286d511be27fc13988710e7a0f0c61f8c530a7a203c2d180f500ba1bd422682c5071a23cc4248de50a4615cc00f82ee82af03d449089b3074e24fc32189f882a7069c35486d907a905361008142825b148c17b84230ee1046e36c870c82270a7441541038b1a27fa07dc197033e0b9a076c6bf0f5617bc306898b0cf21c143f58389093227e41ca858112da22241ab806d076a17ec36f86dd04260c643e987df0a8623d41e4845c80bb1eac35f850701ea1d343a28191094a0ef413d85d70b2e1e0437a844d058a0e3447988491bca03ec26885811111011e00e801b017620a2009c9ff01360544232829b020227fc232816502a20a6c28680130072011c232860f05e613f401e4047835a00ec0fc805d008e07d405087610706149c179820b08ca163407686bf0e7a1e4c3dc828b072503b60818427086a03b2081c5850176116c505855b04c201f2080c50d007204044d482f30c1d03d62c489fe81df03bc31e40e993e6060405c40df8eda12ec22340cb8f5a0c7a05cc9ef13e60a6c23e40b785ca301463d84a900f501c62f688850dba0c3a030c9f700c201c2055c9f70e8a1e9414340a9938e26243db409f93ee1a644d08250802b005421c809f040e02a41588613006b003c04d84ed006902a62c689f710e627e204fc0150b1a27dc01b89f3001a0aac2c4879d0f2a15a409e80a90b0a00542c3858d091602ac0a7825d02ae027c05d8469013a118c12781450ada19f444f84eb098d02ae2c689f7087200d443989f8815311240de80a910e627e2054c00f0176027424d84b6813f27dc43989f8806b04f40078025053a156424e402581760c3448e4015802a)) (q (ReplayFast.packedGroup 6 0x852108c18b042109560c5825514010cee0c5867e83f3062c0fc4335831604da198c18b0a1d0b660c5879c859f062c23842bd83160e9a149c18b03e907b60c581ec83c3062c0f040d5831603520e4c18b03910a460c581ba8517062c48d42898316069a141c18b121d09de0c581a2833f062c0cf427383160d02130c18b033506560c58194849f062c3c24247831614e2114c18b0a65088e0c585188413062c0c3420583160e92019c03313dd071e2eb8780838b30fc62983c30675070e33b89ee836f047c5bf82d907e61ef45f941b58c8e039a0d7cc3f077a09dc45041a591f616f433180f4821304241c8416d8d7e1f6415e877280df05b40ba865b00dd035e4f9842d01ad068638c88f2833b0bcc370870a83331d3c20e418b8b1227fa0c4c46b1121060e14589f282c335fc6c086690e46233c00d863b0dea03d447988491bca04b623f8573025904e64c58099045a27e204cc9ff005e040c02e809880eb119408187250f2e1afc32c85f913fe0ca413c819b030e002401787ab13f21a4447583e3049e246c25a87cb047a195c1b9863f061e01d43974135862e27bc1ed854f043d04160a889ff0a1a27bc14d81030f561afc08287ab0d7e000410286e10dca0c3c11885e900da03542b341058c1e082c082410b82060d0428782090752194448d405380a6042a099c053022504c637a826082330bec1c44105814200cc3a940fd838e22d207cc9f913de020418b89ff0916122424384ed05c2085c01789fb045a035425140a593f608b405282cd01aa188a02fc19101fe1b8c02f861f1bc900766f88df310fa13dc00e4097869211a404b40db9bca017a053c11f16fe2db42564097812e30140328bf112d1025e4f7811f16fe2db4256406593de02ec24589ff02fa05fc36780a7038a025c1b6405f9a32365423b88b10b5a165c2dc80f511e621243c085d7114225546aa403f93de022c05d83170a9e122c272855b13fe16143f480fd007e11d4099846d08be0ec439c80f8807f0c5c2a7848b09ca03f42ad8569045a27fc4f7803f01b6016c1ad81b50b0e086412381a502d6045410b805f00ca14d4298809d066a252c135872c81b713942c2809d0f75022e18b854f091613940c58569045a27fc045852b059a05ac106408b831608b4168816b0419000e01d89ef120e05444ff850d053604942638933000602e4216871701161afc1a5820f017611a401f403b8076029c4f789ff045a0c5c2458489092e087c040820b042e0354251403b920e27fc286815113de0a6c4c5803b120e27fc28683170a9e122c2648317120e153c24589ff0a1a139406d84cd031615a44f781510e42355414d8585187e05a46ca822d0fd2262c6eb84bb01a2091c0d2816b18a61a4c45b8b6d16fe11a40b9811f017616340c48c7b01fe237c0828119114a226c098813903ea027426e4105987e2db413980bd16fe062431685a307860aec1c9835b038a058201dc21f024a130425f8081091613b423f8229014200cc44d803b0359029e4f7890702a21c846aa89ff0a1a16141e18c3f02d2365411682bb1bae0c5c25d8487020a27fc48384870a1a05444f7829b059e029c09a82cf02a227bc14d89ff014e14340d48bf31a06121c3908d55078605a46ca822d13160c5c2b4854f031613942c681b7043203440ad816b18f607ec06a8693116e17b44838dd713de0c5c3c58b6d0c3a30fc5bf8789017a047c0c4850911be12ec31685a306f2165c1a28c0501ce261c0b282b91272314a09ac1250d0504162128223099204142a7818b09ca16342c381350b120a4209ac0db02d631ec62981350d2622dc17e8b6d16fe11a40b980bb114a06241c988df01fe0d6c0e2875902c31a946818d190b4a0de433a88470b2e22844b08164814f029c2e789ff090e27bc0a887210a1a0a6c0b4898b062e139406881610ad2056c0b58021030e1a4c3ae85ed018a1dec23480fb105e12c43a441618d7e241c16780a70b9e27fc198848713de054439087e913160c5c10f864f0006023c266842d0e360582001c9ef120e087c04089ff0a1a0544260829b0e4205a418b8003120e27fc28681510982173c4f78081011e24cc14d818502fe060430785d3014e060c0cc80508307262c4f781a101760584115871f08c20a24186834e8007000c05389ff035a03940698469105d0586117816913de223c0b084b1105505864548625117a0c4c0b084bd035e25dc2b1400393fe14340a884c10b9e087c047829b024a24cc32787210fd2262c30780b909ca133438d818301160674426820f0b1e000c25883f0830706b401c803308861512052c5810ca20452028c3170f16241c4f789ff13e60a6c0a8850d043e193c4998125098202042598683030a183c4fc81830002029c0528051130a0e7a0c1c3170f1627bc48389f3043e02044ff850d02a2130414d812512661a0c0c189f900a2183c05280a70002193c0e1880301aa0a4c1cf41c3920e27fc4f9850d062e1e2c0a884c113de087c040829b024a24cc341860f014a029c00089f90966193c14181c3106e17b441980d50716185a0e1c85513fe01443f4898b073e1eac23d81c285070c5c3c589ef120e27fc4c586d7050627e411683170f16241c4f789ff0bda045406a86eb0bca122c1d581850d7e0e5c4f943ab93f208b42f680d500b627bc36b82ad0055) (q (ReplayFast.packedGroup 6 0x1e5c2c9823b00c227e2023cd6b001201c44fd846f023e2dfc0608c3f002a30141478bf1050a27cc28388d10a12040c63d88df0d7e02dc03781a10dc618b42d18d1b116223fc13d83c318a606ec4ff804701962db42c9406380f2013406a8217040e002403889fb13e61afc081800d13fe1e6c041855d058209ac029406180ee1bd414c80f500b623cc13f87f680a727bc4c0805b053227e2026c9ef001201c44fd846f002a027408f8b7f018230fc602828f17e20a144f9850711a214240818c7b11be1afc05b806f03421b8c31685a31a3622c447f827b13fe003419483c318a606ec6eb8713055a144c1438b6d1302014c2c9804d00c212ec0de837f00c6030c4f740639aaa261c2e085d712920b7c1c482fb0176063403186f501ea23cc4248de5016a033417f406193de0ab46b580610892122c06580c31aa9018645880610db6110a030c9ef1ad6375c34f8061118e0e1c44180cd1aaa0b7c0d488d50b2a170408c40c3811a17cc06184430292020a065cdd7130e16542e085d712860b7c1c482fb1166063c0b0407993de002408f8b7f018230fc00a8c05051e2fc414289f30a0e2344284810318f6237c35f80b700de0684371862d0b4601c468d88b111fe09ec4fd83c318a606ec6eb800d02f205d40b880010522032c6b5809d08de01e44fc8207021615d4065809d047a1fea03cc713055a11245b6898100a6164c026844300f204d44f78713013a11bc145820d0002110c1998083083a01f209ac69f0b1622046aa838711aa16542e0807705be0462085c9ef001201c44fd80cb08de00546b58291023e2dfc0608c3f180a0a3c5f8828513e6141c4688509020631ec46f86bf016e01bc0d086e30c5a168c68d88b111fe09ec1e18c530376375c2a7869f13f208f402387e5070e220c6aa82df130e35cc4a4838905f616545b6859281970a443f3857b13f1002603889fb13e60022038c9ef00e200544c589f302061afc00681350012260402d89f9079e200419a80cb0a2608c435486d90e0d032e4f789f3026a00340048071130227e41e7822f00b6032c4c581bf066a1abc085828906b506fe4f789ff001a27cc35f810300de04d400480710b0a027423780cb049a15c42b681bf079e27e20dfc1bf04c20f743c6827705120c5412c889e837f08343ae89f8826b003409a89ef002a27cc35f810300de06fc2b98de50ada15c40608c3f180a0a3c5f882850a0e23442848c7b11be02dc0d086e30c5a168c68c88b108ee09ec038809d023e262c1e18c530376375c4ff8b7f0b0a02ec23481410f660df4378887d03fe23542eb82df0b7203d44798849035207c41f341ff820631ec5b68590835323540d441f1900227e20dfc9f302061afc0378071013a032c4c5800d037e093413b82890d5e042c40089f8821727bc00a83850d7e231418a87150e0e016c015407193e61afc081800d02162034038410b93e61afc00682ad021603520dfc35b037e27cc006875d13f106fe06a810a837727e44f982cf0aea0db40ca825106f60e7c127800d11d60f8c3d08475013a02b406a8601047a24f440286430d3606fa0d4c077060e35520d0c9f30a0e30fc63d833d032100364f7800d13fd05a64c380270b2a0e3c18081a101e9054e18288a3034904e63d5820703fe159a00ac9ff006e27cc00a89fb005d00564f7801513fd04d62a089f882170a4432689f880e309ac15882c100e101be139806f0df60d42082c9ef088610bc04089630415020e4f7820b0736020a07cc9ef1b2a05843b68d73130e35541cc875a8133062c09c4075831627fc01786bf02061ab43d28875053e20fc41b8215068e1b7426a405d83160262004c18b13fe00bc35f810304f200240c3819b00ea262c1a5880b078201743e781bb0cad02960c589ef0136041204bc18b026901960c5815280bf062c085403f831603e200ec18b0149000e0c5801d0d3a27fc4f781f1005e27cc14d81510a1a000c01f81a8803b18a415889ef0176017c2db801c80bf314c34e8c3f07860bf44ff858d18f605a415d83170c522dfc1f689ef120e02ec15885b7003a27fc2c68c7b0d3a2dfc3c48c3f017a154c46f84d302d20aec6eb84bb00ca27cc5f8802f0a0e0b9404b875900bd0fb63c4854f017a0fb434e89ff02fe000a1f6c55317e2237c3ac8969120e27fc34e89ef0b1a31ec61f80bb1bae12ec4f98bf10a0e0b9402f43eb831600fa045c18b011501460c580508433062c10c43e793f61fa44f78909132215aa1bdc18b06f50f760c5816a858b062c16243db83160c5a1eac18b03b10f3e0c5822c8197062c06542d183160b420b2c18b02c90f2e0c5890a81db062c07640138316004a068c18b01a100860c580208157062c05540a9831602a208ac18b02290f260c5883484af062c12b42638316098a178c18b05e10f1e0c585a88673062c19c8a0086a3062c1a843b98316241a1dac18b0dd50ec60c58746875f062c443436583160d9450043ab831620920efc18b03bd094e0c5825284a3062c12843a783161e2a120c18b04810e960c58786847b062c11e439f83161e720e9c18b03a50b760c582dc8473062c11c4237831608da1cbc18b079d0e460c586608463062c11841bd831606f2117c18b045d01560c5805485af062c16b438b8316077a1b6c18b0ebd0d6e0c58794869f062c4b543418316) (ReplayFast.packedGroup 6 0x1f143e8897102b200a40c4405988221db46b983bd1a0500de6b585070c7200dc6bf8d810822129406388cf04b234146298005045e236a02bc9ef08b20e0c43e402d93de2db44ff81b70b1a31ec08f8b7f005a00244f789ff065e0ca423580bb0eb6101c1dd830904020e94395402d9aaa015c016819280af27bc4ff850d0b0a0474194846b0b6a02740a0858700ae08040c0814d10621404107851d0182042c5054057801227bc4ff811d00b211ac04e81411a060cbc1888de50b0e026c6b583290b3a161405d85b5053a0edc038845b00fe1994090856d1416147402b8dd7032a093c25c8551040e151202bc9ef019627fc0af8b6d0b562dfc3c4857f0b1a31ec61f862d0a12237c2d181b7078e314c3d286ad00ae27bc23283290a1a0cbc27684e50c1e06741a0405993de032c4ff83290b3a05445b685ab16fe1e242bf858d18f6047461f862d0a12237c2d1829b065e0f0c08f85b507b60ee425d8dd701a221f404d8d03068a0de42cb80b113de0a6c4ff832f0b6a09cc0ad8933043e016410085448163314c2d28847077a175c3c080b10dea03d447988491bca05740618071041d0476102828306b501fe4f7809d00fe1434197832908d602ec1fb86db076e110c30781430a020d4c181410b93de11ac220840d0105024e61f89ff005e141c602810318f600140d0819113fe00bc00f8c05038602166aa8005180a30fc1478553020631ec46f86ab04e220ec07f85a31a060d141b4850713fe02140c881a10126143402380a509da060408340859aaa0ef4042410791d2040c602833d0d7e27fc3d584890402180c35787010cce2692042c0cb13fe0ca42eb8781060a1194039808481630ca46eb86f501ea138447987f50fed024e04d89ee811316344ff40858e1e170c38a867b0e2202144fc824f032a08bc1c881c9033e078422e8466810b27e4042898b079e0192042c0cb1aaa346c4c385d70f020e243d885771a0501ce06586bf0bc60e746aa89ff061e13444c38de50bae1e0418281a50b7203d44fc88f31092375c0ca83b9049e17f46b586431ae61a6c2e6401f816227ba002c089003e042c4fb89ff04e6095c00281850d7e222c27d89ef13e60a6c0a885e501a202e2002c9ef0112007c137812d0d5a042c4fb89ff04ae07040d9870908d2016c03987750bda024c01585b50176027404285270a3a148c1aa8845055608fc153824b0726073c1b2811d04260c6c0028321041e0fe444581070d3d01ce4f78089003e09bc09681c100b611a4356810b13ee27fc139825713f609fc0f5848b0832222c27e822302c215a422888e700e602e2044c10b13ee27fc1398257032a128a02cc00913de11ac2da8329041602241d68059105a08fc12280dd0da1007e4f78dd70136042c4fb815f02c204b400f810b00ae27bc15280bb00e608fc151844313de002408589f70662122c096834108ca27fc19486ad002e0bcc192811313f201d438585cf09621f3438786dd0dbe107a0b0c9f704e60cc41d483b105221d0a0afc9ff0d7e057a039c9ef021627dc096827300e616d423289ff06521ab40b0870b05da267a0b0c9ef021627dc13980730cf6001402c85e480af00244f78465013a02ec4fb89ff065209cc63d825713e62fcc4fc850d065e13b4272818109c2183c2c28587094614bc089808908b604844f784651a060a8405d825702a206641d3800913de032c6028b7f1186100c1b581e9023e2db413288df0d8227fc05d89551aaa119435681b1068a0da42cb816113de02ec35682571316015c1e480dd0725058668d83270cea015c4a38de50b7203d447988490f02175c1de81b51141007e356810b13ee27fc4fd898b003e057c3ba809393de11a405d8349003e27cc14d89fb0d5a27fc30a829f00b600ac4738393012608cc26783d701b201ba0afc9ef13e614340c28377037213b200fc9ef13f6262c356810b13ee095c31987b510ea0a5435f805b04260a7c23480bb005600143ef8717072608cc124830d029e007c3998176826b057c2b982f505ce128426b412d801227bc08589f713fe09cc12b833b027a128c53685e5091604642b382c5018a04b4007811301c62472096c9ef021627dc4ff827304ae0cec2f284a309160464162856714da0314096814f006904b64f789f713fe09cc12b833b0d3a179408c82c5025a27bc00489f713fe09cc12b833b0d3a179408c82c50562080c52b8245079211a4087886f01ba0eb421e412d8d3e00d2093c9ef05621a742c287f306b224cc14d81510c9e147c2a28125114a0914216810f04b6048c3d3411993de1a744f9839506c1042e2c689fe81973654004c9ff00122652061c01b025903062b684ee816b1ca40e3408984160eb4038408386ea27ba03cc9fb0a3a0c72038c4ed04161444174406f93de27cc14d850d12f5018e1a789f680c30f140b2405393de30fc5b6811f16fe16941b3404d82a21d4201bc127031e0222004c9ff006e0022023c9ef065d00564f78151053620c4092820710c900364f986bf01560682004c9ef00c63554023848313de030461f8015180a0a3c5f8828513e6141c4688509020631ec46f86bf016e01bc0d086e30c5a168c0388d1b116223fc13d81bb1bae261c2eb82df001227ec237809d028227fc2c28079009a035408f8b7f0786314c006805304d60ad42be8b6d0f22)))) (q (q (ReplayFast.packedGroup 6 0x87c040829b02a2049400a89ff008e009c3d583290436126436586a904160a74325810105e60ba4072870b041e07cc037403d80da0b6400080e905c100be30b80b905b1005e4f789f302a20a6c3d589ff018a185c02480d30bca1f02006c0270d7e0b5c0658015180a27fc017858d1076225c63d8d55004e1eac35f85e3065230fc284862d11be00341488465007a35ac027800d052230fc00a89ff0b1a20ec63d801701fe095c13984a2802f032c01380150f561afc2f1802f032e194c01e8d6b08ca003414889ff0b1a31ec41d8c05112e30fc28488df0c5a355419485a3077e012c017800d052235544ff8987002e095c13984a2809735cc3b6804b13fe095c13984a28097005c37182c30c721e04182804a809f001404980ff0dc6261c2d182c31ae60da403985d70e1e1e0432983050eda012a00bc9ef013630fc00b801513fe163463d8507004e30140c881a1008e143430780a509da041a025c7ab13fe06941c48de5049e0e444a98156807b00341488015004e1afc3d583db01521f9c1c8828904ee00f431788bd116a24141b9830f0cdd00f60178015004e1eac042400d93de032c017800d0772375c25d801513fe163463d883b180a225c61f850911be18b400b8d550d7e009c3d580310472017c02e83af0542314c07f898b013605bc10b85e90b46346c1058443061e27e4681835f02921acc37086270cea0de419e81a1009607342cb857702c900364f78017004e27fc04d800d008e143430784ed09ca09bc02e400d819635ac00a89ff005e163463d883b180a225c61f850911be18b46aa86bf0a0e009c3d58bf1067a02dc1ae85a3009e086c03685f90afa1e5c01e8d1b128a0d7c084803100ba00341068987130626242f485d71ae60abc18787810eda27e436c8305034a0e24449824f032a190a027c027009e026468d404f819627bc004801513fe00bc2c68c7b1076301444b8c3f0a12237c31686bf17e202dc2d18d551ad6009c3d585e3002e02140cb8653077e026c105821701aa0d7c31c8781060a017c16c81a11bae0e2407c403d802a009c4c58064802f032c00a8c0513fe00bc2c6883b112e31ec6aa80270f561afc2f185070652000400b848700b230fc05285090c5a2fc419e835d11be02dc2d1804f019627bc00a89ff005e163463d883b180a225c013800100b230fc28488df0c5a1afc00b80a517e202dc2d184871aaa1eac2f1832909760ee46eb8465015e0bcc4fc8d0301da0d141bc8d1b006208e4162805d0b2e0ebc15081a104de261c0b78655007a059431381390aee213c043804a809f35ac23282f3064a340c07685cf132e0d1468d823900be0174084899918a62a343c0804f0e160c140d283890db21b7c449824f032a24c202cc7ab04a607b432a82ea805f27fc3cd89ef005e02fc4f780090c8a27fa017c00913de1afc01387ab13fe00bc01387ab05e100be046820104420a04322401593fe00544f9858d005e27da02bc29701ed00564ff869d06521af400a89ef065205ec017850d027a0cac06b849d053a121c1744037825227ba018c26107a100b64f78489090e122c4f982e10102025a014c9ef01760c34078829b01dd009e0ef89ef0012032c4ff802908fe163463d8de509162dfc3c48b6d0b5615fc05d811f187e0f0c284862d11be00b44f98bf1044a25a42d18d03132e074c6298167108e12944cd827b11a619146028d550a0e06bc01382b90bae375c03b87b10b2e0692016c9ef13fe00a4244848701360eda014c00913de27fc05d80290c8a3552014c02d17e227cc014838b187e009a014c0cb13de375c4ff858d18f62dfc5b6811f0f1216ac2bf802d17e2099446f859905f227cc01785070c3a168c602838b01ce1b8c16183690b2e30fc1e18587005212ec018838113de032c4ff858d18f62dfc5b6811f0f1216ac2bf826511be166417c85a30dc60b0c1b48597005e141c6028d03077a059415c857718a601d468d403193de002406585b513fe1614235809d0282161c02b80bb00620f4c362845b1a06282c1de80c10bae083c3c080c3026100c600489ef13fe161c235809d0282161405d85b5006e00244f7864907b627fc2c3846b013a05042c286bf0b1a0ca405d85b5084e0eb41f480310246229450583930192020c09984430332083c0aa807d00b209543bc815a80b3062c04f8a00806300244f7864908d602740a080bb0b6a00c444f86ef141609ac1c9808300b604cc0cc820f061e05244d3403788b618ac2b08a0b02460cfa013c9ef019627fc2c2858d18f62dfc5b6811f0f1216ac2bf826511be166417c802f0a0e18742d18c05069e314c13e86e305860da423583b9013a05042c383c3006e1e04182805913de032c4ff802f16da163463d85070c3a2dfc602811f04fa0f0c4c385b50cd2220c0618de5034a009c15c8d0280b3032c4f78b7f023e2db41e189ff0b1a31ec0178c050a0e18742c287890b5615fc13288df069e314c13e86e305860ee42c3846b013a050401b859905f2168c1b48781060a35ac20481690b2500a64f780cb1ad611ac04e81411bae27fc2c68c7b16fe2db408f87890b5615fc0168bf104ca237c2cc82f913e600bc30e85a30dc60b0c1b485970b0a30141e185b500ae00dc3c083890dea03d447988491bca01644f7857305ee2044291809d08d602ec28184d909ca) (ReplayFast.packedGroup 6 0x141c0e181910ade05941e24021804e004c030802d004e004c1a489ef00c2012c1038067002e00540098027069227bc006800904c20074015804d18a6012c14d88bd007e02ec4c583db000631ec602828f003220ec28488df128a07f402c84bb1bae15a42a780210da61b342f6808f0e0203cc11b8053129621f406680da805b1794016805080cf01441fa848709120b82030c015002e0034065801d0a0e00ac026803f1bae01646aa8c7b180a0a3c41d81fd0006142446f835f06d2165c25d81c3032215bc0304065869227bc004809d08d2087c047850d02a20a6c05d864f126609040358681096200e40d684e1105d01360138013111e0f6c3f482730756074c35686310bca0f5416e82770916240c02882190d1d012e00980270056007444783db0fd227cc35f804b04e61ab4318834107aa0a7c48187150fb5012e00680cb002e0f0c4f78015003a27cc2838bf1007e047c5bf8dd700b2355463d8c05051e20ec0fe80030a12237c1af83690b2e12ec629856f02ca2db42c9402b93de003406580170786005401f811f16fe375c02c8d5518f60074602828f107607f4001850911be0d7c1b485970976012c015800518a6013400a80cb001a27bc00b80591aaa000c00e8c05051e006441d85091bae31ec0fe88df06be0da42cb803f009600ac00284bb0b3e1ca40b283c5014e0642026c9f317e2141c2b7816516da164a015c26b0055012e00c801d009627e4006802700262a4c3cf888f13161fa41d983cf120601344f7802700260f3c549879f111e262c1ed86f90552019401380130fd219ec11788b90fa62154271406593e601440a883d702b6139c3bd84e901a90136381870706321aa418588030d2603541ee804d0bca0f5413b848b126e01442bc8a0c809700340138013003a223c4c587e913f20ecc1e7890304320c3c19b868b10061a4c06a83dd009a17941ea827709160dcc028403f801a18a44fc401993de045c006801d003200fc03383e107be0f6420b840f0096019431489f880cb27bc013801308fe16140a086d10176161c28d826b022204fc33e837700b6135c357840a8097005c006801501960074602828f000601646aa8c7b0976375c6f2804b001a18a44fc404b96fe230c28481fd1a06237c1bc835f0b2e27bc00680cb0b0a375c36880bb056a048405a8322807f097c04a803b816627ba00ec03b07b627e401f800d004e004c1e782cd01aa245c1ed87e9003a0454111889901f900fe00489ef069204f404d85d3006a003c05d825d029e044c48e80e301ba0f2201dc013069227bc01389f302a214340bf89f9089e0fac08c803f043d000e1e189ef004e004c63d880f013600ec09e80710076000c032804b17e20b1a001c027002611a400189f880e327cc5f989f905c214340bf805d090e022c08c406f802e31ec07f8bf105c9019600b802718f6141c03d804b17e2017c4b4405d93de005c5b686e8809727bc01381d30916095c139815b0176026c01d813d0ba6161c16281268077005c013801318f6301402e883b0a0e1afc07f807b009602ac13982bf05de011c2cd83d50f22070c4fc806d069a00ea02ec34913de005c0138c0518f627cc5f9829b02a220ec07f825704e6074c068815b091624cc0fd84a900f501664ff89ef001202ec4aa404f8d7e08e2026c02707b60ed2025cbf10951011e01382730ed100c601380130f5617bc0188581008e0832024c0170786003400a83490196355462982fd02e631ec46f875906be0da42cb833d0ade24a46b98781034a21243b6884b0289011e009802713161afc354811b046100f600b8789017a04ec28488df0b1a31ea01dc013001a1f8c3ff836e8057004c4f7805b0bde00aa017c02700260d240c5803a804f27dc2c689fe802f30fc1a44015801a3462009c9fb001b27fc006858d13ed00364f789ff001a27cc0238013013613b2009c9ef002e081c4ff800d13e6077c0238151053616141948587005e119404d80270026012c4f780cb03be30fc044801704e6314c00a89ff001a27cc5f982850b0a007c10388310b0e00bc2ad8049002a3014468803c809314f463d80ff1ad63014005828f0aa6237c17c80471aaa346c4888013009237944a2835f0212013425c8325020a033444183871a061e0433a8152809b01246f2887d1a36375c065801f1aaa0d7c1b485970b7203d447988490f022664681404b8a8a089c05782ed00f218ac170860f028e10340f2823507f1009e4f781df013600344f9820710620824130801513fe011c0a8829b13f2009c3d583cf0bde1a4c308830f116e04bc0c084e10082139c038844b11c101264f7809b01860574107829d00e100be06589ef002a27fc2c3808918f6077c6028c3f051e005c139855311be00344f982071062098400f8d550b0a2fcc01384bb0772375c01785690ab6008416882c71a360a3407f835f06d2165c254801310fa012401e81908093032c6eb89870bae05943c086f501ea23cc68188490aee379406180cc807b07dc08581fa805f27bc00689f303be0ee44ff8587002e081c418815105361614286822707ea014405c864f126601341b1860f09fa01ac05188170219005e2f289ef004e00340ef801713e6054414d87ab13fe049401789ef03be00344f9821f01020a6c0a88125004e27fc01e800913de11940ef800d13e6)) (q (ReplayFast.packedGroup 6 0xdec0108019003a27e200cc00313de002400c83b9075a121c2c3858513e612cc3678037012a147c35d402193de000c00280250562027419c401d804e004c00181950c1600842c0892f003900860138013000a000c2c083a30c85007649f82108037000c0ca84a28033001400181950aea0e42007c9ef069227cc41884b2801327bc24e8007004e004c10b80d5079e27e2003c02700060dec10b8054800b093c001c009002e003400a8013004e27bc0658dd7005231ec0038c05051e001441d81fd0006142446f83a10b2e008468189ff1ad6262c05d8469013a25546aa86a5001e006401380130d7e1ab402387a5056d006607f81630e5226646f28d730f0215cc188838902da028402288c0801f00244f78015001a032c00b8013004e00a463d8007180a0a3c002883b0a12237c00189ff13f2007405d89551aaa1a945bf898b1bae07f41d085970a0e00846818d6b067a060c33a81630e5226646f28d730f0215cc1c4816d06ae1db40c886330ca5001e4f7800513f227fc003849d001e0072003c9ff090e001c5f88005005200b400c8565003637942b982e705ea129c3934019802e0d244f783ad13fe001c5f88285017a161c002802918f61614172850911be00ac00b801513de009c009800d0196340c40d89ff090e000c4fc82bb005231ec0038bf1050a02f42cc836b0b4e026c09e85d3000a00846eb814f006a00640378243065a37942b982e705ea12ac393402b805e140c0158de50036111404682d50f82015c1e6402f802e00a463d800717e20a1405e800505ca142446f8003075a27fc24384c105aa028c00d8de50ae61f1a016c017004e0a1405e8c7b11be00f42a98b7f00bd00ae24385250269006e00b8015001a032c0098d5513f20aec0148c7b1a06001c5f88285017a16641b585a7000600140108dd702c6098c037805d0031001e1a489ef0012026c4ff813d0ba6161414d81510a1a05fc1ac802f0026009c4f7856913f2026c4ff83cf000e122c2768217072d001e4f789ff02fe14340a8829b0d9e00b4009800913de27fc2c385850ab61b3c28f809b027a174c43b898b06b202bc1d6841d0036001c4f78095006e1b140158560800f083c0ea814b094e0b2413a8293000e11044a8400793de004c004829b13fe14340bf8151035a1b3c28f858713f2161416d82b3000e1bfc06780e105c620ba017c21f024a00bc4f789ff02f900be24e84ed053a02bc367864f041e10b4278889501b2034c12d845b0a5100b624e80a100661ae200dc9ef03ae10b403480950d8a00aa002c9ef13fe026c4f981510a1a29b4002813d02fe0b842278487015e076c08c855b0059001600b802918f62fcc602802f003600c41a48015002e032c0068013004e375c4fc82bb005231ec6818bf3050a02f42cc836b0b4e000c4ff8c05005e0e842cb801b13e6007c6aa86a5004209cc3d28005180a2fcc25440058b7601ec434885f070e1e0419180051bca08742f283e4806320ec07f402f802e0a1405e8c7b11be142425485ba8037005c0098349001a005406589ef000635ac4f9801f1aaa1ca46b989ff14da161c4fc82bb005231ec6818bf3050a02f42cc836b0b4e14340a8829b0042161404d8dd70d4a0e840b189990b2e37943c0847f02ba0e24170876d015e19a40f782d3003612ba014c58d13fd00864ff8df11be6116427984f5005200b4010897918f5008600a83490196005c0098dd7000635ac01489f3003e35546f88df309ee25d439189f905762fcc14280bd0b32340c1b585a7077e165c4b984f5180a079c468850911be0084254807a805b27bc4f981510b0a161c259817f04be025401b86c5084200ae095803a805300240098027002e27bc4fc83711bca37c46f984f509ee0aec4ff8585000635ac6eb810318f600a44fc801c80532dfc01280bb08d2027418688c3180a25541c98141021e262c35f805b04d60ad40e0812101fe012422080288043003406580151aaa000c6f88df309ee25d43918d031ad61ca46b9876d100e0e2200ec01302060f3c0138031009d006601382c48007040c4ff8013001a009c02c87e907b600ac45e802104d600b413082090ef6000c2b486d3039622d44fc8693031627ec4c587e90d9227bc05d8091062e223c1a489ff045a21fc1c6883300321a8c4fd89ff120e262c0f1822b045a11d436489ef1066007442c86a3045a0c5c44787e913161e7c549802f0f3e0c5c45d826d08ba068c134402f805e0c5c0d188f704d100be1a681a703b225bc133813703ea115c0e8401d81f627cc14d8151003a27cc0a8831713de27ec4c589ff0ad2056c0b581870c22186c0ee84e6803b06ac18f40198b7e0c4c00c89fb13de0d242b481a3034e0d3400e8187033604dc30d89f3103e20740a887210926087a00ec79f08e618442c68286803314640b58187026e186c4f98041103a0a6c0a8872101d5000e00a800d002e032c01389ef005a081c00e80210f4a00ac01f811f16fe375c02c8d5518f630141478019107607f4001850911be0d7c1b485970976012c4f78349117a0fd403284870c1e00bc4fc404b93e600540658017078600342838c5306be375c5f8856f03fe0592016c0cb002e003400a8013004e007401087a5007e0f6c6eb80591aaa31ec602828f107607f4001850911be0d7c1b4859709761794114848b00a2) (q (ReplayFast.packedGroup 4 0x4011809b001604f42e98195015e00d424e821706f627e41e780d5003a091a005c009002627e41e7801880130d24000802313e627e400f850d1aaa002c4f789f30002026c23f8009093e02ba005cde5001a086c09e81810912000c009802707720f3c1bd834f041a0d0c366800a801b27bc000809b0ba60b8424380ae800300344f780270026004400d89f30a1a054414d8001008600e40c2844b06950036008801b13e6054400789f90002000c0098027001a27bc2f789f313160dec24c86110d2601b4106834b0fd6175409785bf09ce07cc23c401193de000c00b8015001a0d240658013003627cc00f8d5517e627e415d8001180a0a3c04d8b7f08d202742c688c3126a00f463d8063038a07f4629835f06d200441dc8002802335ac49487290f0235cc18280df0796379400480110621006e00789f90002006600980050006009c11786bf04a20dec349820d0bda1d7405688f506b60af43bd81f880170f0c00b8015001a0d240658013004e3014147850918a614f416586a50576002c68185a10b4e0e846b584e504de163463d80ff0e5226646b98781060a0f2c06f876d03861fac391400f80260f3c4fc400993de27cc0ae82e08003009c009800900020064103827301aa003c010858113f1006600180270012000400d825708d2) (ReplayFast.packedGroup 1 0x4ff801313de009c04d800109da27e410b83cf01aa001a000c9ef0006004c01380050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480002400000000800010000000080000200880100000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480002400000000800010000000080000200880100000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480002400000000800010000000080000200880100000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 76, 87, 91, 101, 123, 156, 175, 210, 213, 231, 234, 250] 0x4000480002400000000800010000000080000200880100000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)

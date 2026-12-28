import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x11e23445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x117197) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16224447889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2c45682d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18bf102ae)) (leaf 0x1822c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xce19431823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1662ac51883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a432829) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bd)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822e45a839)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f89b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d89d)) (.fork (leaf 0x18624c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b88f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1101a1) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b5)) (leaf 0x1e22c457831)) (.fork (leaf 0x10915d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10f18d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1a433827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1887092ac)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xda19426845)) (.fork (leaf 0x1622bc558a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c437869) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422744c821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c638a7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4d897) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111b3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d88d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x18ff1862e)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c728e3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x107131) (leaf 0x10d1df)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842c851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da39452865)) (.fork (leaf 0x16626c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6288d)) (.fork (leaf 0x108a0f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x72064)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x10c175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722d459895)) (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15629c51883) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x118a2f)) (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11718d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc29833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5b036)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15787e)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744888d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d639c71863)) (.fork (leaf 0x12223c46889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ca19431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1151c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xf616c2581b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xee1d439863) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18c7112ae)) (leaf 0x1822c457831)) (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x102131) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d459895)) (.fork (leaf 0x1021842e851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da39462865)) (.fork (leaf 0x16625c49883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x102a03) (leaf 0x106605408))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bf)) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x10116f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19626c45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21a432829) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744a88d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61cc3585b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b7)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x11218d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc558a7) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x188f0a2ac)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742681d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1181df)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722d452895)) (.fork (leaf 0xd619c32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x19631461883)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d639c718a3)) (.fork (leaf 0x11018f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1a432863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x15229c52889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1111c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5788f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4d897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x10e1a1) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x10e18d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x16a2b452825) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1101df)) (.fork (leaf 0x13a2344580d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842c821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ca31452865)) (.fork (leaf 0x1a62cc49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c43786d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x1be2844f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a232463889)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x1021842f851) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a432849) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2bb)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5d03a)) (.fork (leaf 0x1131a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1578fe)) (leaf 0x1622bc54831)) (.fork (leaf 0xba1542681d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xce19431843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x14224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b44682d) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1101b9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x110197) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3aa443984f22f4413943d787b60f5c1014435947e2904100442b8b9a088c0d7826e884b11b4211c59b0add10464d68410883727d44f68b80882f07544ba84119362082218ac31503fd10365b6859b012e08b2204c80d183a201a203c12f0262080a201cb6d0b3a026c116440196522c5c2bb43ff8b3a15ba1fec8ef151e29721fcc56f07ef0e041bf81fe87eb2db411b8bc1046507565b9897103aa25d21f9c2d306610fc61bb837503fd0fbe21d844907d7251c4f243e386be0d9410143c5a04a40d2164c2c91cd50f0e1648e68877f0b2473343bd859239921ddc2c91cc5095e12b8d7a876f095c6bc43b584ae35da1d4c2571ae90e9e12b8d7285530aa46b643a5855235aa1cfc2a91ad10d2e1548d6686870aa46b242ad855a353a1a0c2ad1a990cb61568d4a86530ab46a44325855a351a191c00b1a7d0c7615c8ce886330ae4673430785723392182c2b919c50c0e14b8cc685630ac465b4301856232d2159c2b319510aee1598ca684cb326415d826519150bfe15d8c8685fb2d84312417596c605d217dc09d05f310fc09042f786fa07fa171c77510150b76408875f0fa50b5e10a866512a61962168ce7d1cfe0b2e17b8b708593397c0008e60805304840148126858f01545b842c594862914100402f866200bc19c42c396d21f4c60087d0858332fc66082b58cde2daa04fc09f16d90ab66a182271a890aa66b087791ac50a2e6a88bbd1aa509666be8d7f033f067c3cb8b6884af35bc1158d70849f34bc6968bb71a05058e0888d188017002c6948d190496002c15b82b91a52058c66c8ce919f6002c15c82971a52058c6958d0f1a22340c67b8ce70582335a125cced176633ba0b1cd19199e2e9c668400b8586058c15c8ceb056e337415a8ccd056232f412b824f04b20a2c154824b001640cc8188c4c8017002c62d424b849631a2154c2a918e50a2e1458c8084b30964648424f849e328212bc2ad195d058e15c82b7052e0ac41598cff1a0233b46778ce919b2336c6678cc9196e32a4162826504ae32246458c8518f2058c63b42c59932324c08942c385720adc14b8d131a2a340c15e8cfb19d2336c160ccc7197e2e8466042bd9a0633b45d78cee85770aec63a820f18ed0aee12b8c788573337c1148ce0856f0a5c15a8cca852f0adc15c829704ca095c64d8c9d192a32246458c8518f2058463b42b9856632aa15bc2b119710ad615a82b3055a32b215ac2b119750ace651800319490ac6658821519650ab61278297193d093e12c824f191d0966145825918fd0a2e154828b18e10aa615482ad206240bc62542ad80163162154c24b18cd0a5e12782651919093e12c824f18f90966145825918dd0a2e1458297205e40b462442978016315a145c24b18c90996127825718f5093e12c824f18d9096612c8265205a40ac62342658016315212cc24b18c5095e1278c6b04ae09648149027188509660058c5084af092c62f424f849e095c81590291889095e0058c52849f3184125cb6318b9002e5af8c4e801300245ff800a849300245fe800a847b00245fd800a847700245fc800a845f00245f8800a800f00245ea800a800b00145c88006845700145c78006845300145c68006800700145c58006800300045c48002844f00045c38002842b00045c28002841f00045c1800284132d945b08b7c84072d8c5af8b7a84032d845b28b7883ff2d7c5b18b7683e32d4c00541ed96a2002a0f5cb4d001507a65a5800a83cf2d2400541e1967e002a0efcb3d0015077657c800a83b7288400541d9923e001a0ebc919000d075648b8006838f236c00141c591a6002a0d6c8d1001506ae3c58006834b1e2400341a18f0e001a0ccc783000d06363be800683171a5400341898d26001a0c3c691000d0616346800683071a2400341818d0a001a0bfc683000d05f6327800282f7191400341798c86001a0b6c6050005058e301800282c31804001415f800e17fc002415d800e17f40024159800e17ec002414f800e17e4002414d800e17dc002414b800e17d40024149800617cc0004147800617c40004143800617bc0004137800617b40004133800617ac000411f800617a4000411d8012179c005410d80121794005410b8012178c00541098bbe0022083c5dd001104162ed8008820316d400440fd8b66002207bc5af001103c62d4800881df14f400440ed8a760022073c53700110396229800881c7114400440d9889a002206ac3030009034e180800481970bfc00240c785fa001205cc2fb000902de1658000816b0b2400040b3858e0002058c2c5000102be15d8008815b0ae400440ab856a0022054c2b30011029e0c38004814b060c00240a383020012050c17d000902360bd800480ef05e40024075829e0002039c14d000101c60a5800080db0524000406b828e0002034c0b70009019e059800480cb02c40024063815e0012030c0ad0009017e055800480bb02a4002405b80ea000202cc0730001013e0358004809301a4002402f80ce0012016c065000900ae03180048053017c0024027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16c230bc76b16d50b3651a875d10720afa05cc001067200bc05c82cc87f316641fc46118b3a0fe22a8c2150cbe1962230c8110aa10c7e000831e82a3089c230815702a1154e5b488150aa502ee10a80bb012e01e22a3c2150a8d135610a809b00f1134e5458a8d09aa134a262c6a309890b7616e8b68845b2db425a84b904590e0e1c183fe8c1b1afc41982d68c170f445d283ca8c131b9460486ea8c0f278460a89e8893b15e45e8857282531274094444994821122302c86516d50eae1d58b728c07000446e45d9847a2d0a124c2490bb1180611486968bff25cc5b941758ef205d22fec001059917ee04f8b650cf117e64ba8b72845f08bc51145f7844e05421d6c3ad16e50ebe1d78b7287670ecc5b94459845e11621d8c3b116e517d6115878c8be7085403c453f841e00c2184c005061108ee11d853e83a7074c5b441cd839a2da2037c00300dd07260e48b68839f073c5b441d183a22da215fc2270ea908c61188b6c846708cc5b64007800e0afa11ac23516d90d4e1a98b708be31f4c5b445e18f9a2da22eec249169d0d6e1ad8b7086a30d445b8400980122d52196c86116d50c1e10a8658856700242f0424b95ba144452d40c3865a030c69b824f1a5a34bc69c872b1a32347468382b319da037467740c38bba0c1c68c824b0bba030c1598d0919e20c142b482c106020aec2d882ff19062e5c642424b9a06341c12582b2818733b40618cee8bdf0a6c13d41cb83962da22f6c8a30cda1b9a2f5cdb1103236ca233c46703fd171e00485c70bc117a640882e28bcf10240c688150411179657785e3958230cc55c45b18b62325a183c3071a4116562ca8ff88bbf16547fb45dd860e348a160c2c1198515a62b48cd28bb70c345b845d796da027415385868bab3f545788fd68b933b3c1b38ed08b8b3c844d98f22838f27840e384da81970cc406583328b83209c10682090b7f001410145bd9c8a0a7c72145b99c2e37cc6fd45b793f227cc18783308b6b0ce45ca83348b67036c2e7827a8837106c4f24447935e26ac5c043578a4a06542794323968a189a14fc29f16d90c6614082708607089411181fe857b2bbc22342b986ae2dc215bc7b30f6a0802156c20f0c190aa63d787a704010a5e5b5886918362192145c75d10c1095e4a9894f0401058e1ec83d516fd043e4f18c3713bd002e14585b304ae0aa41588d5f055a0c64181800b052e0adc15c8d3f1a5a350467682bd021e33bc69786c31981043e6638cdb02c633b46968ccf021d058e6748cd719ce33f468781631a490c0e1818cf70646093c68543198646093c18c8d0f1a4e002c6a045b384b23622145cd9d1b3616cc6c5828b1b1916ce1588d5b074a0edc1a0c2591b0d0ac61a085b3060e349c15883191a2116ce69e83071a42346469d8d2f177234b2183c2b11a1a342c15e82b384ca33ca158c265060633e2132c3070b6616d415882b30b6209922dac2c1198916ce2b48cd48b63324c02b8c948b5f39440038e528b5b3a2c0028e8c8b573a644988e9a8b533d6c2208f5c8b3f167c7e58ae11f99167e5b48fcb0a2a3f322cacff50a223fca2c4d0150492405a18ed01d0012407a18cc30319fa0c742b482b719b10c0e18c858905820c0a2c4c56919ad161e1168b6c8adb2dac58a856b8eca21822b4cccf013e33422b0cd2d1a5e1cfc39c82088abb2dcc1b582d30765155630986e2863f0bb418f82cc8aa7186c3ea45518eea2022189c00106260b54166454b90ce2daa2a3c9590cc619622a2c779013e08b229ec447040114ee52f8c2d14c114e64b78b728a6f217c5b5418d90060634403453596da08d41168095040608fc11c8b7e8a5b0254101437996da08cc11680a102e90bde1bc82f6846f08dc5b64529957630945614527878e031c1e6451d945e28c4100451b8f9e2da2288cb2716d514363928208817302e410144ff89ee13fc5bf450b82e208b2283c0c5019207fa282c47508e607fa280cb7108820d6a07ec005020203f418444f196e625d4616897689d70f8c19944df84e209ec5e9889889b725c45b944d78b0a118c2bd44d58e761cf45c044d395222a345458a8f04121cd439b8b8089a33eac5498fac899f10441e489c313920822266c3e306b1132e51e8ab889930a84263c1910871122e1b6848a80af015c5b844c58cc61b8a22ac96708a913064b284c089873fec2d28ffc8983248c4f044bf8d4a259c4f044bd9016301440444bb947628e4100435586aa2dc225bcdb71b9912be2188b7e895725e45b944a98eee29f2253cfdf04763f82252cbcd04e10f7679083dd1e45128e7d58fad15422a8c10444a186da15d224ecba30249126e7798f0889333da41178f6a892b3ffc24a449797ce15da241c48320111256241900689272a345458b80888311045b844498f1e1ddc224448f94fe3104541448d8d321962245c5850ae512263b08208890f20c43aa44858d562792241d003047a4012240c83f107a080223cc96308f111fe3cf8ac088fb086c137447b8f2a2b1223cc961040111de0c381990411117e4018c1f1009116e5b487cd183e1f2a22bcb2d16662e02227c8a9089d105e20b8b7288ab2594100445396e20d645ef835488a3249c55e435986b22dc2227c9fb089b1aac371431b86220c2c0ff431586360c52224c22710721d643aa44478eee200a222c2270eb2)) (q (ReplayFast.packedGroup 6 0x2c2201ac0350a7d1876392861d0e0a1d5660386e48e531c9c3948b808ea72dcc47987518cda136a255cc0909551d3e56b847a8e9b2da456e876508b5066619681990c090bbe17785fc884310845028b72811f00e429f407b811e01ea3a5c58f0afa15ea38ec2990e390b06408820884cb3c54795424f84ca093c160474981021a023a3c08107611cc6140873116d51d1676c87439d5e3b0a0fecdb103fa36ca3a0cf2107da3c8a01dcb6904061a0401d86ca8e7b3e3c7cf444b813a04820c5cdb1104e36ca0c1c44b143505fe0c1817f0bf106160c581850bf11cee10b821903fd1cde3ac82008e6b36c440f8db28e670a1413f8b7e8e631d945b4472f857e0802396cf191e5d01ee03d85f28e4339b41708e6e8e3f0a8438ec1a904dd0bc617885fc8e370a6c23e417b8bc205ec2f847199f463ed238bc68d0c76120c31f8341092a0eda388caf300111c3614084c88e1737946fd47098cc20c1a383c26f178a09d2382c61d0e4a1ba235dcacf144a1aea27ec4fd06ad1c0e5b988f1164a136a37ac677060d145e28b84f28de719b445886e286331e543d8831916d10a4e13f829308711bc62eb86ef0ef229f2377cb6d0b4605cc2eb454b865a06142a546ed8e46199c37346bb8d421aea370c56f0b3a2db2170c8f305c22dca36ec9f113fa124a369c50300820cc2367c231177e08ca356c21b0d591b36450879111311b2e5b481cd1776074a065cb6901961a040e642f7835e06c417b46158c2a0ab2363c02f07ad1b163d487a50401030621b80c108151b0e1998bd9066d1af633487230dcd1aee5318a6111da1ad63b1820883af29840eb8a5a8d6322843cf88988d5b033431746a1951e2a44104469996da08d45d4823688cf1e7c5688ac488cb1194233469785a617f234ac2f30bf91a4e0fa81f907ad1a460b785f68d1f11c423781fe839307245e181ca8d0307d40fc82028c8b0b7c28783308c7311ac31bc5850af518be14c8281032209ea316c6b1060d18ae49789de8c4f27e42108b728c4b3cbc79883dd1e2a3bdc78045699f5e15a2311cf8b1f390ef67be8f51077918667938f3a8ba73bf478b45c19dfa3c422deced51dd516be7558ebe8b5b3aac76245ab8b5e16aa2d3ce0d1c45167e7068e28877737846fb4343868637321a5cd911b510c066c88da285a30b4431c8f1285a30b4431b8efe85a30b443178eec85a30b442de8ed685a30b442d68ec085a30b44180834b077639d2168c2d11d590c062cf83010c5a38ea2cfc3a70c5638921d3c3a70c4e383a1d3c3a70c4a37e21d3c3a70c46378a1d3c3430c32373a1a1c259074e36e212cc2590686369212cc32504b2364a018c00f001a083c028831b006116562208a1280f30854062807f043201e22c4c81f040a1702243c7a51456089c3bb875d090d12364b18661042a20ec33b848c8897233434042af968e285a044c2af011110a62258428810f112c04340858b4e0212109c5d30425099613286448583099468e82c10b3e34d2192c265064a162468f44a7894e165231ec63d0b29190625386408d1b18f4320468b9f523eea344cfa71f751a1e7d48fb88d0b3e9c7dc46839f0a3e6233fcf851f2d19ee7a383c28cf33c7c79a46759e3a3cd2337cf1f1e65197e78e8f328cb33bcc78546579d963b8232acecd1dc1194e7658ee28ca33b34771464f876a3ada164ce2f0591193671882c88c97381470d46499bb237ba005c00b1b89191e0058dc28c8b347419242658c8a099467a464599e2342218ed00d06390ede805831c874b40348084341a0164042061c0c31b590bfe0618daa8017030c0058dae85630bfc6ca40c38c8a0d041db83a501860ac46ae464585fe3662321c2ff1b2d0c76807831c8907400424145959fe21652320cfef0b29177e7f685de8c7f3fac2ef44a79f92129a31ecfc7094d16c67e285b08c773f0c2d845699f8215a22d4cfbf0ad10f0e7ac83c2877f3d5c1df44999eaa12642d48f62893312647b846399df618de774862f9da616f675e85ad85a23aa21dace7b07690ea673c83a8873f39dc1cf45ab9ce60d2a168c3bb0b5616b473882d11d0116b62d68e8e8b5716ac74e42c99c820b22194ce3f06510c1671e83048b5f38e418043bb8c5a0eec2d78e370b7a391a2d7c5af1ca918b6710862b9c16189e6fa86259bbe188e6e586199b6a0e9e6d0834384b2363a192cd33058109662cf8259074e0d0c6aa8d310649096612c8d808b3f346c2c4ccf11a090aee64282ba878b320c15d431d878a0c742c4901a863b0c7481143c5878a167c2c490188b3f0c7481044a7894e3f742cf8fd2894f129c7f345b18b623f6c2cf8fd08b63129c7f245698ad23f642cf8fce8ad3129c7f143c3878616a47b343c389323dd21dfc3bf0b523d921dfc4991ee50ef61de85a91ec10ef624c8f6e876b0ed41de82d11d110ef62d68e96876b16ac75243a987520ed41688e86876b16b474a43a98b563a8a1cfc39f07520b4474243a98b5a3a4a1cfc5ab1d410d2e1a5839f05a23a0a1cfc5ad1d210d2e2d58e9e85930b241a585bd1c9d0d2e2d78e5c86530f0c19485bd1c990ca62d78e5a860b0efc18285bd1c950c162d78e5886030ef418085bd1c910c062d78e5685ff0bfc1da80c31ab20e7a17fc2591b090b0616083a906960ca46ab42c184b2360a15dc3050ad20b0418082bb05fe) (q (ReplayFast.packedGroup 6 0x37fa46cc5cd0a0a15ba44ac6390b0a12723c2cb6b162a152a390c21b0f091a0e2498b81163629722d5c92711290f0e2d58682873f0f0c3414305860a0e7a17fc2ff1b7d1a9e0618dc08d071a9c34143b58d4e3e521d4c3a90e420ed475c48cd87523ad2465c3a91d650efe7a283be916f037c466484f916e2daa41bc14d11951e6609b811f125e21920d3c69d034d1d6650088d88c33051c30c43198f560c62356c5cf0d591b8641a88370dc118b641986650c59162e288858a8c2b24ac30a46f588de213a1bec95f0de900d606480348433086406f837d09a90afe41887590f320afa041c2b516be020a1a5c3c5069523964fb869f13c9238e14d823291c3124c26988af0dcd237e3bc823705362db246ec92f125a0802076c0ed16fd236e06885f291b319b44788b2512f5235e3ac832c91ab1484399456d96d619b4458856c91a73d0c1df48c79062231a0c6caef03192346029853e919f036c06e83ea919b03840ff461f8c3e188419848cb8d421d8c52e48c78eba0afa30ac6350c29186609b8949120e1862462cb230bb922fe2e7885c8c7311a423581fe8c6f18dc31c846903fd10ee21d840a87d727dc1f548bd81a2035c0ff48b98a3a14a233fc5ab0cfd1c5e2688716916709641a184b703fa367a456c5030efe205a453c36d1ded22764fb89e48257049c5cd812a8f6b3cac24cc7b51e7e1262367c6cf16d9225e3738c010dd10b0640a82c08e2f3c847fd8f0d07923c6417a8f2f1f361c5a44ac93106721dfc5b841a5834a0822449cd2f1a5a04e243fc88f13c227dc43f4891963e177230cc51d11d2180a1dec6190779223e4aa836d16e5223649682b690ff0db45b9487d8ae22fa42bb48778f6628ec55c487196d2074c5cc81d090df1e9c5778a3b158121ae42b8201125a277a357c6af19de093c68c878b017e340c19248698536049a433c197033607fa432caef05522ae2431c76515a2296a06ac0d50405217e6fd8e108fa31abc3e8485d93d230444ef43e9962e0fa242cc3e916e5215e4ad895f0401214e496895b13c1213e1ba82d306160bba26bc36d0b3a135a426c277175a09ba424cb7105722f741aa4847813a08ca422c0d70a7d1dee4a8877a908707fc283853e90832544416c9f713c120ae5b685a30a15209606888129047381c3ce8e0890432da414081cc902f0cd45eb833289d713ec2754813813217ca407c62713c920363538f92901702741e5480185b2080a3ffc66904111ff60908bab02451fee30b8a5887970f345ee83ca875b2dcc1d98b9f07591fe616582f50fef2a1c60e8a808feb02741e647f3809604a23f8c3e3066915464518b6a82ff2dcc0bf85508fdf228c33686e28fdb2da428187e28fd720d458b8b088fcb2724350800307ce080a3f1c041039513ae18784ea8fbf270c10447dd813a2db23edc9c9000608223ecc7bb16d91f56483860284772a4c11d47d396da08d45d182308fa327ec4f0420b93be18ac3e84207840e082c0b147d1925a12023a7c9270e9d1f3614f87cd16d91f3e22a8b088f9b02742c347c18f822daa227c61f089d1f2e5138b3516111f0641a856c8f7b1ef401487bf8a4e080a37ac6b30de9087610e8b6c8f7b04bc049812689eb13d428b43ff84360ffa102cdb11b66081410682028f7710fc04e83c68a1b1c8c28640a38396028c0e647b993f6278a3b6c2d906710bce1b582f30d2d1dae5b4876515a217823b4c8c10d991c5e7a18685077e1a3435384831f261da47d184951f6a18ec31f467b84560822321cb73162e1d4a255cb73095617fa2eac5d50e2d18f62ea863c8b571dac33d43bd8eda1dac1de45698baa15a22d4c5d50b5112663b58498878b0f1432143a78e4216aa1cfc721073d0aee1e282bb074e38a21d4c7210751193e390864e85ff0f1417f42b1878a0ac2061c3c501850b4615d8721078a0b423dbc2bb078a0e9c7114343878a0aec1a14259878a0aec12c4325878a0aec192424f878a0aec127464980161922346c5d50d19129e2ea84a68c83175432045b18baa16c231dc5d50c751a0e3b686828cff1db433f43bf8ed60efa1e1c76b1e920f0a3dac76d1f011a9e3b68f828d471a8c35382008f5b05c42fb41a791461e4a0d1c1a3034e07fa3d1c17304691a6e13b8bb504f1185634d87af0c291e860d781b103fd16e62dc8ddb1bc91d465638acd1701154e5b485530c3620543a8479d90f221d41044125887e049c092809900a207fa3cdc77f08b22dfa3cbcb69050206740e5479391821eac44c478f87c2034c10147519832146a1f4c9f70ea10f861f083e916fd00f61b2803d066d1e362d18b6c8f1734bc3958d2c8f1306a43c3c29904ed1e1614d80bf04e91e0e15d83c504b217ac25b478193ee1aa44f0477f86c20d8c5bf477d87c60bac1ad477b93e627823b9cb710b923b723b8c4830c7e12543b44767959e2b0a323c8e914b5002e1e286470ee2367c3b7876700151dc617f800a8edf07f46c5476d9eee28f47bc43c59aa2185c6a942bb8eda0aec31083c48edb2da41e2804505751dae7a684211e951da6809831c8ecf0ac4061475b833a147c27947318bd63632143c2870e620cb2071cb05160229f201ac19b0069011e4e485388067011c019853e81b3038c06c83cc8e1b02fc3864757888228341e847258d6e18d415640cf819e03344f04705945a) (ReplayFast.packedGroup 6 0x18fe31f8494893f217c5b840ed843a093427484e501da09f413b829116d903b64598157043a138c26c84e709ca21f42be849f066a00e43088b6c81cb0cc419a80e501d922ce272824d09d222cc4fb84e5043a138c43e858109b203c45b5866d09ce0374481884f04fa0a04371836f066a217c5b8490389ca087412684e911d522ce38d8b6c893f139410e84e310fa160442f8b7081e315f424f80f10aed217e290877e8f8b1a7c50689e68f83251c50688e4849b1aac3e08b6b0cda228c42f8835162e240c4fb8297065a09345b688b305021f12459c95113ee19b44518b1709b213944b088b28f8b1f1437148b389ae29123f6ca1f0dc629141b7840f06611f065b5885f120619b445184d909d227dc3e081cb0fda26ea345c9d5136d130e261868a8f0727544d288b28d4f27544d287828bab130c2ea45bd921616f215dc9a513aa0aea32cc90b0cb1126e485849a85a3242c4ea89a50d4e0b423dbc9a513aa1eda1a1c9a513aa0d0a12cc9a504b1093e4d2824e896f275425b400b93aa002c6eb8dee8907130c241449589861252534c90b1ddd299e4ea8dd494bf27546e84a0192163bc23e4c36f0f92072a381ca010e05217e5b6885f12aa138c27283fe947f19b44518a2b02f21b8a515c8a30bda28fc304485f96da1394271859d16d619b44518a2b14be290c4fb86ab125e086c3c5885f08020cb430281d51356216a52fc37b07fd15e62bc8bcf0ae106660cc841694b32dac3368b2511da276a094c3470251292e0bc8a4783aa276a522c1d510b528ce3ba8a9112fd28ae27184e51466290c5158b6c948727dc35589e0948300e40184a3f86de28d621083308bef055c2fb4a33828e052446e4a2b86f60ffa514c1650bed288e35588989443228c4fb86ab10b5287e20a86d28ee3130c320877092c718cc41389628ff7185c52e8c3d0ff5287648981cc8fc7244c56887e316d1285e0348a168b3f167c1824a1b96d201045094a1997c20cba50bc441141a0f2250ac20307c60b3c19b4a1396d2055c508c50f039528165688ac09407029434c49ff887a0aca0b3c16702a617da4f7c50f065d130e2618b6c8c9327546ea864893d31b9c60186ea93bb09145b6485b90b617b4371847782f211da39bc6130e6d276e19684770c0927660ab869093af2dcc4a389f70bf127566e3821d1b9116e66f98dff0b71274e1bd859d131b26342b749cb8a2a272a4e8c03f06ca205a4e6c80d1f45217e231848b8b3a122a425cb6b1096217a4e5c50f138527163d585e493872a3c53146218b4e0e9a1b7c621008a2da203cc09b06de01e24dfc29b117a1c1a4dec1ff0a0e0fdc26a49bb808a1b8a4dcc5c1077926de4d285eb16d2081444988b2936b381c1208e089363091442fcddb1c12379442f49ad8536036c38349ab8536067414080bf0b9a09ea388ca0f0e2126a610088570c05269e2ce85d6864b0c944d2cced19de03724cccde71bf62522250c59d094124e604e89389327232c763492b96e628043368538924b249449582009323026c1e3498d97ea15d23c5c831106608022ffcb730a7230dc2ff4325864a093c3c58d189107213c44188ea92ff2a0c6178a8487d30b8416f83e892f71ba43738897008a213c0e5467b87ce270c33d4979813a2db24bbc2f50b461eea4bac09d12dd25ce1828e111c4d25c6039858692df0f1c5f283c892db0a6c140843892d727dc4b543e987d22dca032c3ab00ca0eca4b5c66d12f525965b9866d12c905460b88150860b1a9c18243a78d4e0e9a194c6a706511936353864c85931a9c164496596e62c5c26d482b96e6080c1eb82d90761085e415821716d919ee33d820292c71eac460880685cf0b9c2fe4465883e2dca09ec46509f613ca046c42f027a04b203bc08d00ee0742345cf9b076a3e8c34585d509a23ed246bcb6b0cda235a3a4c3b3075e0b643a448698afe160c47d42498b0609223c4c5cd0f111d5e1fb857286e3027443440d586e225545b9405b88821d5c02f80d480b3016402d858680bf0f4402f83c686d3103c1b4840a8ee73b243b9496196d201043cb49598d3a228c44c49578b8a3c323cec79d16d51e263c48bad0e3920be6d8882f1b6525267098ddb077506960bd81a50be1251653e8c3b14fd1ffe3ff8b7292870b043b282c2928320d43b440a196da0a6c11980a10b0d1ffe3ff841691db2dcc4d688ec92771a844828a8692730a6c2c3493780ce08ca49ac091025524ce00b801107ed24a62008923923a2c22490c83b05ad247e5b8835b17360ae248ec8391076080248dcb710a5601541a8477b924e1dea48cc29b0e0d245e57784d9158124562878b68922714545688b689223027421b83c6921f21f45b585110b0a2162353ce35109e38ca061c6a7018624346d340c3818636fa486cdb11b662f2c6cf490b9dce3b941b8895516e524265b58b150659240e5b58835162e19b430b88a3065924063b288f111ff296461d8a5a91fb249c5128aef159e2b1247dc1fb03ee2dfa47cca2d09022c2247bc663060d23d621b802891af2dac58b88b11072235a479c3030c7217da0fecd8d06962da46dd8dbd03fa367c18044a5819a0a04139c4a504e520b612b882c90230db4447882d16e513e627c851688bf2bbc22f476196d220443b085f091db23bc25548eb84e22ec413b48e796361762325c64b1be6)))) (q (q (ReplayFast.packedGroup 6 0x2dc41a38a7510862a761fb85fc9537062c25b481f903e1b8a4b6c92d055111a605f896c820f11ac23488bd0a1e1ec44968b71020e18e410a82a895330c943868d0294232da41408a10952f28f43b34a9595de28b43d585e2951b27cc49389e094232da40208a1095070aa42f14a81852a09e253fce2b065129f67d58a931f5919ee313833c87db0fb433d456d808215b215bc2b70a3a2b0253dcdbb14bd0cf619e833094f32af461e8ab894eb03240834a738a3a0aa45604a71922628b45604a6f9a0636345b484b70f061cd42b0476d86be1db2536c9e101ba0a6c21c4a6b81260fb41e44a658b1236ca4c8c3811321298e76c8a6894af010441040ff81fe04b251ac2a705f50cf619e832e9457017403483ca820f0c440834a1f8d4a20b2184c35f0611175e0b785d693d312dc6f349e794a6293c26d49d99376080a4eac4b7077527261eb852c8e833c8479187410cf5177e7cd8f8709a218922d4c5a9092b177c24a49c39d623b0a394c7290dd119ee4e4867a8a7b0aa429e40ef9db229a478040e781ce03bc0e849bb96e20ba41af8358936f167445e809d06fe17f405983c6934b36c46d98205045214fa312cf0d1e0e1892296c3d1079a0ba429649619c4e0c12491c4b71bce37ea485c2ed078d240e01f836506691dc604e80a08c4b3c6433c86250cfe234c342880d1f463ed431d877091af244c56045fd85da17f2459ca250ecd220e182885f8e8a29a2423c33917320cda38cc8f711b91756342880d0e321752144c2890399204610f89d881e703cc0ff47eb806e00c23b0c37b082a03342054677813a1ff215fc777057d18b633b862c8c3f28dc59a87ea8b7b16bc2de456d882a0cc22b5c8ef14c913a65b58b250ad5111670389dd1c1104a63bb844481b3036427284e916da03743ac40f181e2187a004c8c30011036609480d916d215b40948b6b107603645b488d70ec21dee46e88408ec32dac0948b6d106a087427484e50e970a6c06d826e8bcf24e45b640c186f61054060451b96d21e54568876089cf17a410486330bcd138e5c084d99176288a23bcb2f17010e7614f884c87170dec4084247944a119a0d0cb69102a186c28d412989ca138c5b6821b070627dc06c8b6909b2139c568879516d619b459288b10eca1dac29b817b0be2187c0d080ed01e30e2c1ce857881cb23744cd88f681b313a42728b6d01b203743ac40d996da1d2c09480d9162628b427484e510822abc497892d0b562dac48e84770e3613942748b6d0e9604a44a880d9108224b44978b6b123a139c26c89f716e2086c5168aaf162616ac23b831f0e0a169433685210ef603c45d888eb109e0a0c14b86e301ca091c42344778252086c5b5866d1626228c1968297135628820eccb2511de07644b5412989c613945b6812912aa0ffa094c4e509d211dc5b6875916e213a42728b6d08ee1c6c5b6859d09ca138c27384d916d62c9433684770e9627dc4518a430f5610fc47e821b125e24b443e856f0f162f9c3c98297065a04a452247598d561c6a094c5b50da603fc094447789c613945b6847712aa0ffa23bcb7116da03744fb80d909c6136427384e909ca14843ac84770eb2036427384d9144a03743a589f714862abc49380f116d619b459288a3145628fc2d589da88ef086c5d880bf11d60c7c427828316d619b45928477052e1b8c0c381790d76217c07247598eb21d2c521892f125a1e2c5b54759843a036427484e509c6139c26c852116da03744fb88eb063e220c4d58bb105062dac3368b2508ee1b8c0bc885f01ca1d640c486ba81cb0114072485f96da16442bb80f7013a08ca40fc1790dcd1d2e3a584e501b613a45b6871a8e971aac40f89510e96207c41a8b6a903f0dec40f48278cda0a2e592828a8e8b3aec5b88ea70b921d1240fc4e309ca2db41ff46958b321a54181856e8fdb27dc371474b96d619b459288a3052e0cb44518b250cda139c26c87ab13ee23f43f64669882219a427847038cda1c0a37cc9dd040507660ec8a628c131d041018f2107ce3c8a2d5c8ef1385160647687fe808f19a4023457d91d2136a29fc81f104e082227cce071c2111de304836f049b27a451a86e6830b22d44578b8081db07540c2820881b3093406c84e909ca2db438d40d98afa13a4272847713ee03b44a880dd108224bc496824d01b20db45b58b170cda24744b288eb109e295c43040d989ca13a412680ed08ee03744208ab5125a24bc27184e709b225445b8853f0a4213e43a58b6b162e24745848b6d0b4a0c7c2bd858116fe16ac06c809c8afb086c5b6453f92a22cd45b58b17124511de12684e909ca036c38d8b6c863f09f4148827681db093427484e516da1c6c18f847712aa03b449387d0831b1be428686fd0319127e54c8a9f170111de5b684e309ca0ffa18fc31f04362db218fc4e513a62db2084c8e910b1041e01c853f068e0cd2076c0ed04362db2079c3f7063d03c607986d281db093427484e501da1c6c5b640ed81ba03b412684e309d213944fb810701e209f413b829116d9041e0848107109a09dc4c6857716d6213c4aa85110b0a19b437386e3052e075423b832c81e303c40ab84e309b2139c272887d0afa160424f8335007218445b640f193ee037427184d909ce1394078885f109e0a0c1408b6b0cda1b8c1b780e490bf139412684e911d5) (ReplayFast.packedGroup 6 0x2792371c58507e215e2365caef1572195449883308d6b161443e42cd8eee0b322eac8d31f363e1c26885d48d5f0a6c10d87068d17376c3db467b91c22b3445a88c48c6b18d440146498b9e1922312cb6b0c49195648989171449186649686188c4b2da431285cf16da192610d89ac8c4b2bbc01a86248c530c2c2fe462593ee2c945128b6d0b3a086c49c877912fe16544b588e914922b0415486a513ca18164d0899d128916564c5898f1289099613283be8b1b07445c981ce83fb07f452f45659db629a2202c5cf080914ce43385ee8a63066c30844c396d20a040cb8a1a88d31afc46e4089811216321fdc9f9081e25921a7ce2711063c021a6c4b7000a26c4102433f9a5e04fc696403596da086c01a84b90b3224e215bc86711d5050e0a18a1e855f035c52042458a221614523405f843626fc0b7805e84632b3c5128ac081ff1b2c0e9861714b5019e426843901920c0a02fc0d101ae22f40ab88f2806b00d45778927116500d65b4806700be03fc01a8b71082a0104577833d0f5629c201ac05f006907663068751056d03fe033805f16d203fc5b58b17146e20d433688a30c0a0cb45b8866d11460c3435589f714421b8c5228045081e1914198891303b1084e01f89ee8423381c704810584821be202fc05f16da2da42e7821b1359017e5b88b6904220a040208067146e2db4577805f12622ae456187b1122619ec536405f96e22da4108828100822db4033859d15de1c8423485650ace1ec45388b69066a10fc19f805f13220f8c08280a2842327dc5b6806716d22dc421f809d05360844498834d0c0e210406e812084232db414d89f716d619b42ce8b1715de086c108836d07020dfc2b388670e0e26fc47580dd044e213c42088dd0dce1b8c41d8a4a84232db43dd821116da02743dd880b12720a6c05082cb07221de411984f1091e28ac3f24211867e211a0c4c18f1021041e35a853a80cf019c0838b6903122dc45778a2514f22b044898b6b164a289433688a30d5627dc497892d07f61e2c14b885b065907c60b6878a83131eac0334181830217ea0b2c21b0b9e2632083c067006b2dc43d58b6916da167407f804116d62bbc5128a79158224c44898335087e0cfc1a38035020e065c1fb8487078e237404f860c820f244c5b4828116da086c020859d0fc6028c1f1805f012a0fdc1e4806b00d208c207fcb6b16d2228c3368a430d5627dc37386e3125e24b44f2804502f20bf43c58629055e039c3d5889881cf076c0f886fd0b29019e5b48b6d00ce086c2e789ac80cf2dac5b480e700ce2db45778a6f12622dc421f80fe820b065c0cd8a9d10cd03fe4fb866d0a1e16745778a25164a2a8c560836d14a625ac5f683cb07a2026c19f889500720cd2073c0671c3e2db47f48df31f363e1c51284d101ce019c5778a251582244c2688f871c3e3fa47cd8ea71b1a0ac40618a671bb637a4681832503fa297c2dc8e2b0652232c6f98de51bf63cdc324864b0592193c5b68b6b16d22bbc7de8a7912622dc475d85c9087e240c76386571dba280432c862514d21d141828e271c22381c70482450482080c00289bb155602ba073cb6900822bbc56089131e6e3a9c6c682b1018619245338ddb1bd2192c164864f1bfe3ef453c893116e23aec2da843f066217241a383e7083e195c70a8ef71c56126c19488cb1d8e3b74500862514d21d141828e271c2237ec6f28a5f03fa1abc04e829b01fd019e5b6821b16d2019c2e789ac815f37cc70889491536208a033cb690f622db41a7806700820a045098b710502010428787b114ea0cf44fc8a6d12da085431c8a9e80cf2db410d859d16d627dc05780dd0d3e027414d80a104662dc4336859d00ce2c92057cea71c3e363415880c314ce376c6f48d03064a07f452f85b91c560ca446589f716d619b45b4834f0a1e3cdc3d886490c960b243278b6d043616747f48df31e1a2bbc7de89e513c22dc475d84411262172476389030caa3b745008659108a346408389b71272027414d848b02ae20440b282331dee25ec5928d9f00ce182478281d50bf20c0432f8f1903121a2c797899911a6389c1cf83050e8a29a47808f151e561264261810504a2039c43885310a7e02bc299821304212116336884506de1ba4380484596e22da42878335067e0d1c287859d0e021eec422897b02ae0fda2d3c3a70b4e177e7038e091046091412085be87cf381c704824504820f8a1a7cb690f622db42348b6b164a3a9c6c682b1018619245338ddb1bd2192c70f82c90c9e2db410d859d1fd237cc681866d13ee0c940fe8a5f0b7237947158dfb0652232c2ef80dd0d3e027414d80a104662dc4033c09d087e04ac17d802900ce0d3c101896f07920f9c2fc45df964a289479b8d8d1f7a27944f08b711d7611044988aad0b923b1c2d586551dba280432c85df14d21d141828e271c2225247038e091046091412080030316080c25b89bb15570c045ce8d9e851307dc1444761876a3e8a202c433061a1d821fdc40507f615b4198836f0dc5272e13e827a90b71aac4fb8b250cda228c219830d0ec2216c52286e311de103c02289cb06792a9e10d84a0954728944f38ac094df27dc55c89e10f021a9425d49b7853616744db82fb00a20d3c1fb87ba8d17340c6c68a6f096e00143454aa19d4e2dc475d85c90b792a7e02089310b6a)) (q (ReplayFast.packedGroup 6 0x4d421781268ad32bbc51b874e86ab188c2b442e5923e0d54025805104060b940ff49bd85a60bc24dbc20307c60bac48f46938d26050a4d6cb1512ba1f2a4d5c29f1315111e45d88c3088d12b63bb84ac934f16743dd49a197c20d4a228c451187e2aea4c8c7b1131f2bbc56044c78502131a4c6c1ff063623460d188d08f73249c3dc464d850219324c5c7790b0d260600f801901260f5c1e6496d8cda27dc373496596e627dc4a389d7130227924a4c19f14091be634f86f892730c941e28da714f60c12144c28916d124d641983068bb737cc2ed449f893e3eaa2c6c58d16d119ce3398306840b08142f58b6892570f8c40b489193ea22423adc5030eb524a62cd8572924b2dac492883110662bbc41b492596d6228433684e8922f05ec24448c586be2312480c49b0cbd23e64a8838291e7199427447f184561fc2464c8a10eca17c2462c2e906b516064fb8580908b2c94422488391d2218a42dc66d09d112263508a610b561222429c1a514c1211656e8900906f2374123482783521744279481d95a228b452d481b9456080a11cc2390efd113e336844e9027015415387f282d705ac0f948118a22296a3ffc09b07950ae616582b88f472db42cd87a286af140c1ab47d5869617ac53d47578b3a1d5a21ac4350fa91fd609789348fe710fc33b4787809a0d94424440b8866102a3b3ce1106511cbe51e8ab88d8b30d449543c391a60f0a34acedd0cb119ee4cc8960874b295c5b44317844a034438340c1862e0302162cac3157a1ebc162431d874a0c7231ac8a3144517d62ce83f70af5178e2888b170af117561bd85d48baf37cc15d45d5886e12122b6c89f0dcd011606c80448a3b230431a44f9919a3b1a1dfcf2d077d02ee11080ba89cb11d428283f7102503ce28280f289b3085428244ad8d8a1cba252c67f0ba912162ce87f489031444589887c889b2db42ce821f0bad0ede051820286830d041db443b8b3a2642057c0af09f10fee40d881d17010e1e186843a870b2dac41888a3104d0cf6127830085df3b743f2428b812e17ca0ecc1910f0d06663e08d18808b01140ec8aef0f56249c53c404596d212d4022819903b22bbc242828b094a2db2145c7b10bc629e451e8a31126224945b8821505de219a0eccb69033201040228035096a0e140ec8481082a0cf45b841d996d619b4451828b16e22bbc3d58a79126207642b6867b147a0bbc5b6821b08460e1c29941d995de29e435588dd16da076410d821508de14ca19ecaef067a1eac5384385833212d45b482810e422db20ccc045096a2da40cc84ad15de12143248b6c833300d40cc8385090228b45778b71061a1eac5388ac116d6228c3368835121229441fd833106de27dc22644ad96d62a5457784850d960dcc4938a97095a086c5b644ad88462db2242ca8d124e1a94354851d0ecd12065898aef148627dc355892f125a121447c84811416281c596899f11ee1eac5398751113e13621c2c199145a2dac25a8b6d04362da458989ad006a2db410d80450b3619b425a8b6913ee2dc435785f501ba233c4f08853125e24744948983133e275c16b86f50ef6089c45e428b96d620c41454199808a2da40cc84ad070a2dc20cccb710d2a139401a8045096a2da4577830d05de0abc4fb830316d619b44518b250f5629e4355892d125e1fbc2f6878b16da05e4211837303311a565b484e50c922db2272c035008a12d45b48b7109ca1fcc256838489cb011401a8b71096a2da415784e513ee2dac336869501ba1abc5b6469593c2279449889870d2a0db427847f38d5607645b5438588de0abc181838483b31eac4fb89e5140e282c4f0892f10a62bbc451866d0f162db410d8a230b36108c45d857717ce13c44d7898503b1139623783030be912d627284b48e930db40b183cc869b3c6c79740af9be62db4057834d1291052e0ac814b0ffd193e5328db08c9b219c21c45f596d201142568384881b1d8c2fa438596da0a6c157840d0d1d0bbe1c282ee82872dcc20f8748823f047c0a143a98c9a0ea2164c2c90751120e164864e874b120c1d2434189060d0232cca010cb11fae5008f068fcb280478242ff85fe299a061c0c314cd0ca671683288f9336f452f45a58b4a2db202fc05f0e3514ce05f85328f6f1cec4de405b941a016a3acc0dd0eb11d164d38b6c8e23086c4d547038a2a1f22371c159106d0a36427828c831311ac0c440bd817a1faa365c70316e51a2e46487108cf7244c48b44b596da086c02284b5097224e21c8c391108d0abe0cd82ae874f1a2c1d346558c721b8a312c1310fe514ce1408532808b289431289c50089127e24f8fac845f134c117849285170a2c5b5419392fe2a1c59c8544831f064c0c781fe8bb71edc1d340e5933603921a3c58700ba08d2004cb370011011631286ab16e201145b486250f561954020833d082a27e44f08035008a2da4020833d082a2db44fc89e5141a24c419a8347017e0a6c17d43eb9c22167a182cdf3133103964cf8a86808b18943558a25008a2dac31287ab15de2ae4419883111b901165b580e50c4a228c01a87ab16d227dc32a85db0bda1fbc51f80450d96103c52c42bb85760c12072c03507d626843128a43125a24bc072878b16d503963128a43006a0fac5058a0713ee2bbc0728b6b0cda19ea072c97f150e1ddc07246f9941a) (q (ReplayFast.packedGroup 6 0x2fc37a830516d50bce1798b728e6f233c37a8b7288af115c58587048e072bbc41b435380960d4a37bca190c891bae3ba851c8dc3166c24b46b587c62004423433786be0cda322c9130f220cc22d9cacd115627f458785dc846f2ba45638ac0816b2dac51e80b5106220cc11b88dd0bb115164f18c3913c108de23a8473117906b63b287d6816b228c51e80dd0d6a06b461c80bf01ae034428280b5139e1b8424388dc835b1eac35a86350c8a036c51e826304ba037406b80d10a0a1bac31a81ad0ef2230c3cc8aef090e25345b6886b10ae2b3438489e509a6027c2a289f1032608dc2d2875113122c6c2d946eb91862bbc4a6897f159a134a370c6610e12196c40f899f13361a843fb46b588e211bc45e46458f56036c06e86b5027a034406b8505017e19144518a3d04d2094c31a88bb11861e642ec8487129a237442b891315a22b34563866113ca09145b486eb13e20b8438186170d051ad605f80d101ae141445180dd016a273c3738661090e2372322c4ed126228f42ec463995de28ca09ec13d01ae034431c40b5947a1762013c0b5004e07fa2b8cb6b16e6254458b867082af26d42df8822827b094c06e826304d209b409e8931017e036c5b581570c8a2dca0abc8a313ee210408f866d13c21fbc4aa894f06de15c428886e102ad191609e893104da098c5b8830f0d6a28dc2ecc7ab15de2ae22d9c87b0bb1093649387d0827b04f45b9826d04c609345b6459f82d2280a1f4c41f00821912126c58506da093215dc4fb0a4a13ca126c59d0af509162c6824c83070dbc3e181ca827b04f45b64157865a185c39b8915039504f609e8b6904d209b405f826304ba094c2d980dd01ae03440ab8b6b13ee1fbc309866d140222a44b6818304c609b406b8157002e18420c1c1ff044e20b412b892d0f16091443e415784c609a412e8253057616cc05f80dd01ae034409e8b6913ee25444f28b71030621044548b6b0fde184c21a879f125a288c11380e7040104f605f826304d2097412985b313ee034406b826d01ba23e45218a8d16e224bc496850f086a089c0ab82010cc625ec2cf8b6b0f5627dc3f786f712a204f406c83e916d51bde38189ee8b3f143c47c89f7091621f44878b6b0a220b84451878b147e291a182cb250ce10aee15d88c516d50aee1368b6d0576098c4e942bb96da02fc13689f704c6037447c88e50c0e24bc49682bb04c609b447c88e513ee037437e85ed16d50aee5b588a312da1e2c44c86f70c1a22320c1c83d108104a64188a3b025106063538ddb07760c940fe830516d6167c15d84451046001410240e791ee198c4d1889701ce060c0c0483d907e20f446e4a21906623720aac15514510ab649782ac91e72dac45088f2943f36cc6d88e071c12111443c8588904b140c18789d081032dcc040882484270b7c10946938d2607323a2cb6d02de1d1250dc0950795218e1878b7088131114204433785b20cda319c36d07ae0f4a2fec8c1053e0bec5b644358c7207fc1fb82d585aa17f2204c82316da000c4da82028757289443140eb8c66205420440e981d603a41d54037819200dc21a4a13947224b45614653940a3aec3294a05951a3aec753899293df28dc5778ac08cef2da40c883a48bef0a6c33b4223844617da045c07d011617ca4c8c4430b8d24a628c852316fd24463b28ad103ad203e2c2845d12511df63be82028f0b244c5628a24834b1e143b281a513dd19e6207880e894b3e1c78d86791222129224cc49907ba3caa4b8c2f5087e0f4a4a6c7ab123d24e63ca891e8b3316942cc89448f0724945b4467196e61aac4fb88a30cda25c42f6465d854e01540f9458d86de1baa296c59d0a59056e5b4815b03ea1632183c65d0ce20c1a353c6a70f062da244dc89b0d05153e42788a304e10bfe17f8db101860ac46c68d8b179236ca213cb7313f2109a17ec36f05f9150e2a78542922f245c5b442e585ca2dc2468c6a900ae24bc30787af05590aee15d8343868624e221ac01111a1051e0a38434918b20d40d347d5833a26423c3c8c516e10d5e18783568e4f1e1c5b8400995ea00220a5c15d0295187e4a5861e8ddb11c410f87ac892f125c2b740bb86ee02ea03dc381044a031403d462d929a18b20fec7d503f90c7e10d831e8033007400c82048d77008c00f820486b7026c1ad85f28ce7259c384456d8e4e15b21adc39907990d4637686ba80570d6c01583508cb7196c3394971903e291a0e4c1c916d101d603a8970940322a440f490996d61d9448e88b1121112265b88359173a0d6a173cad109110b3e16782e693eb213c454827485e30bc4254493b82ba053c577893a8ed72da4458876a93430a6c39d826e9237140c40b482587b60eba3c8cad100822da22a9c07f10490a3e5b8852b00aa268448d428d96d222a43c88552810b0a34042828e8a872dac28885430a6e21e4119478596d620d45b5876511421e1205dc07f0175048e21f812293df1d9458a8a60834707fc0d1805303e505961bd8164938b3c6c33c867f0d0a1a3418e863f0c763ed47d1880d11a624461ee8f2e91e723cc5b545d5802e00441fb859d078d14065b884410a022e741ac40c781b610dc1bd8b6d053624442ea809d0052031c0508202931f2b3c29444a994762bbc254491f944a263a109c365042518764fd861c8e9f189c4fd8338826b) (ReplayFast.packedGroup 6 0x1be4437885683cf02fc5b6829b0436269c04e859d087e0ba4050805d038a080a0dacb73036a03620f0c2ab05650716098804b025900860108d8d11622daa010c021038a2dac5b488a30c922db20e2c8b116d506d617084da81ab1ebc497872481270674139402183fa0ac40108a7b1b4e367c1928d0301262da438688a316d5024e4588b6a8043098c0da81fd1b6607146d88b73064a340c36486d10dbe1b5c2f58735031620a45b4826916e210fc04980d513ca283c3878a0904da0084102864f16da027426785f90c02079c0f08b8084db17ac5b48db31b6220a40e28b730dbe1b5c4d281d503ce2e0458e8b6a8127024c10289a716d908161748b7081270c9468182690bd62da4102809316e210fc1e382ed16d6228c05f807b0c9a0a6c5b642698b3a2db2131c1b503fa0ac41b68b6b1162228c5b48a991b3e369c53d82630b3a2db2131c6bb00320f5c3058b7117ba0ba44c08204836b06d44588b6a836b07f41928d030dbe1f045b982b10d9228344278b6913c61ee44988041083e098c38680bf1b3e369c53d8db116da0a6c05d84390c9a06d41f9426391462daa12ecd9f0bd61c62129c6ab0fd901f61bb88170be601f41f1417f8aea2fdc2b9413d852a272a073c9fb097d02de4b38306814f1eac05380b7107e20d45b540b78c6a2daa053c0db0aa620fc40080b7088202d4131826d01ba2304442888116da035c05f80d10fba029c0738b6d027a154c57787ab107e289c05b8441016a098c2ce836d0e12094c0d240e796e612044fb884112a21674497878d044e1dec2a384c502fe039c2fd82fd064619f2129c7d11391029e05f80b5107e1f7406880d716da220457787ab01b6289c05b826904c6094c12e80dd00060a3410580a700062db422089cf0b3a207c384878d0fa6089c5b986630ef5029e420846716e6029c41e483f81b621b45b9880104c609b45b68383148624bc41f88e910fa144405f8b6b0f1619c2436c26304da200414b8b6c907f098c1368801107e2004131826d10da0a5c5b6486d84c609b4400887d0a222dac42c88f916d920fe5b9829716d920f605a80b708821f4a400c0b504c62db42d985d500e622f22cfc59f16d91f663c586cc8faf2db404a8a1704651f4e2ce87d280bb2db404a805d04651f4e1b689c88fa320943d5876308ae2742089c11316d11f0e44f88ab17011ece3d58aef15890fe600b801108de0fe22a9c7ab11f9144e48389a884930a0c2dd851304910c0e1b681ff0606154a328c6511d763b1a3c6c1ff07ee242a2eac43f013a0bb42ea4771864a0c02097c12f012604b23b1caef0f56235a39bc257008902be05789608e33369c53d43ad96e6058c1d647098ee22db237bc8dd09761762184c023003a0c220ecc21b03b11b9659a894b16111b1e148829d16fd1ad621b83708d3323745b882270dea07fa0d5c763035621cc436875114c10e5e284832e872324c41cb83908d2f15144f2895f11b9166606e824d18721ee21e6c9270a89064e567819280bb017403483cc816f037405a80db01ae166405b82cb16e2269c5b6459986da0fdc5b982270cb5134e5128aef150905b601f806e814f029c03b8698816f05b405a826d04d2098c06e8253016e036c06b80d10a0a16cc3bc8073004e22f41fb80b101662bbc2cc85750c162dac3bc87b9147a134c32d87b3118d134e51e847f16e60e3426980770d8d196e08789f7125e095c4f245b396da16742f344b181aa0db4258455f8bb2069c2438a2089a7244c4a644b3924e22ca258c8e516e511fe568847e884727444e4430987ae0b6418442f385c20cd205bc16d04c602dc3bc855f0bcd02de577816d016a098c12e87dd016e12c425985e6816f25142d28075117a02dc05987d916e105b65b582f3017e16cc2118b6d15de1eac13180dd106a0b3445186350b3a22ec46187cd01b61de424784d30dba1b944f289e302da1152179c26d01ba0bcc1bd836d16e603544fb89e488472dc4211455193e2279222bc931061e29e2211c0b505ea09b413180dd01b6035c21f8457125e108c3c6897912dd108e5b989f713ca2544211825688af277c06a897716d9108e11383f8860b2a443ba848e85e70ffc5b641a596d62c545b48ad1122222840d2429787fe2fa424b424185da1a5a0e8c2e10489064e3c889130ded045602681f903e5044e01f81f90399029e05280a703a102d651280db022602d4136826304ba037405f81150325082e48985031581064e3d588fd15de2db45b588a3135a121c31a88bb11862dc41208931125e237442b86610cb61c2414b8193041509065b6854513ee2dcc2ce84968417279440f86a101c9064e04f862713ee1b745b9897f0326237c482879d13ba090400186b50519045605a826d04c603745b68b6b106a20cc41888dd0a8a27dc5b9859d092d044e5b680b504da098c08980db022a30e410586e116e62dac1c28a211485082e41a8b6a822b036c5b680b504da098c06e88cf16e61b844ae820a82271eac5b680b504da09a4131825d01ba036c17982270f5a05c42a88a231176230c1828b710f562db44ae85b30b461f4c2c380a50122044c08a83e308a624c4187885d157608dc50384570ea10c1637084230b362dcc44785871486027c38c42f396e2034406b81ff0e6e2dc406b80d103fe0c6c05a82f31872035c06881ff16e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec0a881fe805f1d54374402d8b4a2cd424b402582be1e72010c73b051500765b48ad10585003e00788a316d5004e75d8b710b92195a008c01d05d218ca007cb6d109e086c007819d0b9a23aa007cb6d0c9207f46818325078a030c00580211bd6192c2dc8e1f14fe0ea414d884f001e00942dd85c3005a170c2dd8b6d0436167438485b30536035c068826702362db42ce809d04661de47de8b710f1a089c035801105d2004c08d8f0d0d3e3cdc7f4888f09620db443f88a70772273c3808b7311ba3c843318653140a17244bd849b1dba143c32f87e51f0e19fc38b4013890a01743a2820315de046408880130d3e08341038b730cb61c4c38a88048023046408d859d013a1a7c4d383c910fe01a4008402d899210e40cb819b0f6200b421f8b70805b2db4324869f07ee167414d821b013a08cc2d987790e122dc4242852700ba25dc3c68101040605d446d804b011a2bbc0bb812d085204ec027802d16fe005c3dc8509005e24c440b8427066500be08784cb16e60e643ab40258536086c0ee85d516e1005e38987151005004e1f1816c802324c4266400f96da19243e08ef903fa340c19283c50186002c0108deb0c9616e470f8a7f075201f44fd8ea71196194424d86d516e63ef479b829b1be63fa4427800f1226143c7c38a2509a21f5421c811b02322dc475d85c91d8e3b743f2801105c20c9c169832b117a114c1138f9b15de27145618f0111ba217c1be896110962dac42a88fe80232db432487c11df201f44fd800f1226143c512821b109e1f544758b710b9200840fe8d03064a0f140618deb0b72387c53f8ea711963aec7638edd0fca0a6c21c80d1022e13447c3800b0c960ea4328849b0c4e2dcc36a86d9141a3ef434f8f371be63fa40088b7316da0a6c10d83750026005c5b6821b0636211c1f1859d0141004645e886f04c63e6c4e28f0110be07a406a886b12c20df44258b6b10aa298445786dc801f2db432487c11df207f46818325078a030c00580211bd6192c2dc8e1f14fe0ea403e89fb1d4e232c328849b0c4e2dcc7de8f370536086c6f98fe9109e08bc012807d045e2db432489fb0c4e1f0477c8b730536086c0fe8d03064a0084427800f1266004408b8013005e1674050402f96da192403e862713f608bc0078065005e0c2c5b840658f822dcc1eb893313f6189c1d9854901720c2c5b8402583b21abc18b88eb03ba367c012819715de2dc451285c906361bd44a483311b1a06cc1808db1096e3aec4cc8ec712c23b7442f87e51e021954252401380ca004c2a08232802701a403183b08023005c0088015078a030c0058deb0c9616e470f8a7f07523a9c465865109363ef45b686491e6e0a6c6f98fe9099210e46cf8b7106360cc40db81b31b1a36c418084b71332258475787730fca1bd442f8f9b0b3a3c0444a8f8709a22712007c07d045e2db432486270f822dcc4fd86d9141a1a7c14d821b109e0354577826900fa1b645b6864901aa08bc3e08ef903fa340c19283c50186002c0108deb0c9616e470f8a7f075227ec75388cb0ca2126c4f881eb0c4e2dcc5068fbd1e6e0a6c10d8df31fd2213c1138013001e065c42b8439117e045c5b88ebb126217244e88b6b1d8e1db442388af04223b746ed87e51bca37ec708896110be3c041318f9b040a16942ac85410aae1a2c032849f040627140aa8f86840b3be43f28a0d1e6e12c41024269917a10e40cd87b110ce0fdc10a8097011612ec4358b6b15721ddc4578931108e2dc41f180a10b4a166c3458a850db9098e5b6859b0a1508be5b6864913e207ac36c87c116e60a6c42782e105a60b7c1178a250c92283434f87b110ce08dc10a80d516d621ac457875d03d21a0a117c439117a089c51286d50db2283434f80d510d60df45b588af10aa214452e86dd03d32cdc34541dd862e0ada03ecb6d0c921a7c506869710de2db4324869f16e228343dc82af0d2e151449886f912be1f045b981fd155207a44898aa500fa046c08c80d10d321ddc4bf81dd04c62db432487c116e61a7c5b88a0d0f720abc2a286f912be01f40688699154a2aa434b877712fe3e6c08b81e91df2172475d802103fa340c19283c5018637ac2dc8e1f14fe3a9c4658ec71dba1f94005864b0752195c24d888f1f7a3cdc1b38b6b115e08142d284a90d1608ba131c81706b20dbc16584a916d62cbc59b8c070e5108be4be822e840b2dc477c8b7316da0a6c10d8df31fd2225405082331f0e0f8c26889b1069e271203ec7c71b1a2db432487c116e61a7c2a28931141a1ee45b88913154a07a455486f912b6257c1548ef90b923aec01081fd1a060c941e280c31bd616e470f8a7f1d4e232c7638edd0fca002c32583a90cae126c1578697111e3ef479b829b1be63fa442784c90d5e10e46cf830104c60814374836f102e0d7c5b588af04d23e6c3bb897f04da2db432487c116e61be44af869f0a8a28343dc8b71055e09a4498881706ce1a5c10d809700fa02842d284a90d1625f4117426d90ce0b4c13688951f0e134454789c5134a3c0425b867b10bd09b62d2855705e109a64988b6d0436166c34c8097014201f2131cc0716d5081637f86fb057907f65b6884f0dbe1b2436d8b6b1146192414d80bf0e2210e406a819703360fdc5b881e70f8228342a281fd16e61ee449880bb0c9a107c169864483fb) (ReplayFast.packedGroup 6 0x1845b842f98a46059204cc09905f10f96355838a86d31e3c50d433384460cca083cb250b561a84083423991de14e2079c2d301e5056e11c83e281f72db45b880a703d60b0a056c5cf06d100ee5b4850f015a056c020804d07c600ec07d86c287c31104219810e86d310cc186836887b734bc39f8d2c879f0a043f141338cda27dc099882c879302541ed83ca87830f0424443bb814e23140f5404d87c6013410143b9943a03fa1d9cb7316d2010434943878a5a0f841dc40259c120094703437596e63be41ee89b886e70db41eb83ca869f22945668890868716442bd432396d222843b2854b16d21e7c56887651222214a190c8750ebe14da18ac2990502029c10d827a822f045c78043139b4e0eea188c2a70895090e6f9824285f7222455c42e7944a0b9a17bc83513590a9651c878a84272dcc152821307ad0b6e4f482da83db07b423b42e994c60d0a108c92704210b6e6f98dfb05b60c4213ac4f904e9055e4b981570839090e4f4824285b7376c4ea42bd80f203e215bc31509e50a965b982df0b0a0eca0c0cd19049e376c6f28dfb16d606041f58137867e177a050c21b014104ce099813706e90a161b9840f070d09d62e482ee848737ec20e409196da0244121404d83f20134037426995de115a131c58f0afe1272130ceaf0645097602b826284a70f245f483ce848724dc095422396da0f8c042877e818f2db410d80c7053610dc02e42199d6216b2102c95512a215ba0f3c2fd13aa224c32741658b42088a0aac2d504ba36320a4c2f50b4610fc4ba41219b3e0d3a07cc03703fd01862e68060819b0274014406184360182028c05105f501862148b7300c2033451e81b3156a290a066cb6b08522dcc231859d0802029c07c8835061e1b942b880cd0f5620d44608958819b03340cd843f013a0a6c2ea81e70142080c09a838105d21e841e484f50bde0f9446a828481f32dac2148b7308c60ffc1bf83810f4205243d5859d014e10fc04e829b0bde262c42780f9110a02841878aef040a200c02b82fb025a1bec4b689bb080d03e65b5842916e6118c1ff837f070216740a481b308020adc2998b690ed201842148b7308c60ffc1bf83810f42029c2f7829b013a10fc0a481b3024204ac0cd805101f203ec3088155151a13aa0a4c42916e6118c0d9859d16d6100405386b9110e222c0f582b7087e027414d87110bee262c5b4805708bd033621f8148815b0d7c134406180c20c8421980ad014e17441b4406196d60c845b989f702ca25440308b69033a13ec32180d9084d02b62e8806116d2067410d874a810b02542c982430465018627d85d108c601842148b73064213cc06c816512a227dc3218b6a80c3118c0d782f700c222dc176831280c30a6c17b84630ba20c8427d845302ca0a943d08219056a085415e841308522dcc10d8aef019a27dc4a8819d0f62094c13a89f516d62c5c22481d511ba018435a869f0d7a225c4f586fd09cd018603080ad0109033620a83210ba203341bd840a84a7174419080a704a60dec205425382ca10a45b983210ba2254423184fb0842119c20a88a908aa027414d80a711ea1ad42148b73064213ec23182f704c2094c2278b6a84a70a943d08219056a0184129836f05b6080c2ce870888cf13cc06c864316d50b6e1af82db0669115634e816512822daa042c0850105114e1908525104d09c642788a104e10816102871c8887051422c41658b3a059221ec9fb0f8910d645e802886bb012c1ae4429843605b2142c2850e661b1c21e85c6884f173423184f285ab0b5453d87c9121a1dc220ecddb061237cc4ea43f38a222c542ba43df8b4a166c54343c78b22165c3bf43c584121a842b543bb94f61dbc12743b98d020f7c1f288fa84c70154401421f843e098a1bec7a90a390dd635188a90aa90dae4648b6886cf0c042dc41e18886078217cc05505f10d5635288f6849f093c53d87c9121a0cf21a7c26d1b4e1f2412e8d8d06790d2e5b988f1164a1b14365428b80160c0432585b905150d0e76f87ea86573b7c32c4329919a1942193c8cd1d910c9646586508647232c76443119c260ca2184ce1312c10bfe17f8dea8187030c6f44301818637aa005c0c300150bf635383ba85e31a9c6f342d5864a0d2a164c3250789093e127834a858728942af42bd8ba20bdc20542bb8efa2dc205cc8310171013e433804e8043003401042b78ce22daa159c31b08690ac61a185d68557216c5b540b78d6602da0c1c61703050a9618582d484470a944c8422188d6088a01bc311006d051e09b814682ff1674110838102fd092620e8248852b0ba41844025829a0092060c5cb01810a3649389fb08aa181a049c28101250a2e53f82c883bb10fc0ee426d849e0f120abc445003220bc0ab426985b616d2120c36b0481099e51b8798845f2374562421193f61aac2a2420d8116080a102c4fd0f0507f6449833f0b7e1582008c023002107ae02a8a3483d3017410140d385d2034c1e441dd96da027414d87090f7906de1aa8494836725441c1419b817e0a6c3fa4149817e18920a3c14908f2051a0bacb6905b2140c1db4043808601042f0416d8b9a135a0afc0dd0d5609ba0a8c78b11e5045e2b28ebb0b5d040624386f681ab2db410d40b98f4a2562046c1ff0072263203eca070aa101a618781a90575019635587ee809f)) (q (ReplayFast.packedGroup 6 0x7940f182231091011602d8500807b01942098b69050207645b6403b801a28f4003806508262da41408191064601045b6829904361e2435681d90872170c2dd856301ba043c2208a0d16e202940e685150a510036003806508262da4140819100fe2f442e185bb010224c4493892f16e201040068b25144a2db414c859d0872028c01d89f9007a01140fa81f716e2249c498869103760cca022c3f70a0e07e40fa81fb03ee0bb43148a150f1e02541e9842d010a23ea01ec00700ca104c03f85c30b760204498892f124e2dc45928a2516da2da40c88281053210e4051803b13f2003402083b905c201ec0228847007a0d7c1a2804d03e605bc1fb40a38b3a2da402082810322251c4aa8257044e141c31482cf05c20ee40fb81fb03ea07e41b486808077019403f85cf08262da40c8828116da0a6421c80dd0b3a02044988b71001a01042dd85c317a20c8c4f28441141a00ec48983cf01460a241d280a507ee01ac11183c10b0d00ee5b6829908260204498807f124e2dc401d8a25000e2c940068b69008216ec2e18bd1032201ec0fb81f5014a0fdc34886170376296c11182f2814b07e40fa81fb03ee0e1a03dcb6d0b3a0a642098081126201fc5b88a25000e2c940068b6900822f44140819103a60ee417080450e4e1e1c02683f702a601ac1cc404d88262da4032807f00822dc45128007164a064414083b905c2074c5b68299087216745e886290a0e054c0358398807700345b48191007601ec026408180fe173c19180070b9a28944fb8607129e254c432407f80ca104c5b4828103b22db2026c4c30565001e032841316d20a040c88b7306da029449880c5147a03e42e185bb0a92249c1f48b710082107c1d9833701021454284868103a6185c036807f04b6141c05880e9075a001c026407f96e6107c1b6829302c601fc2ae898c81f301942098b69050207645b640c596e60db403280a51262104c5b48281032203144938b710082107c0808337144a03e458a854d0766020428a86810286074c07f850702a60b84074804c81f32dcc1b680a5126203144938b7108262da41f48a250202107c2e18bd10322072407c8507054614445b686910c2e054c0898a5b05c2211c01e83e307ae1d1a151cb7306da12742ce8b6c818b01942098b69050207645b640a5882602940628a2716e62da41b68281032217342a683b3122614a2062c06508262da414081d916d902960528a3d16e6104c5b4836d03220a0406285cd0a920ecc489852881f301942098b69098e0a645b640c580ca104c5b4828103b22db2052cb730392104c5b4836d0322289405280c5054617345e885c316da167424e8b7101f21a440a9852902272dcc20f8b69008209241b682810322244c0c98113074a0a241c983a110d21dfc203882a854701942098b69050207645b640a580ca104c5b484c705322db2003c0a5000d050e5b48b7306da064414083b30a1201041248293098e0a8c1d6816305c2050c07f407f96e6107c0b1807f07620ebc1708810882701945b6821b0f120eea205c6b31241101e216844287df1d9456883c487772b4449c43b58a5e0a8c4ff423f9f7a18ea0adc23f02b50e661a3820286d71a7c3dc43558d6e18aa1a7ca2f0c8d0c8e5b8881316d90c861f183c701410c5656b892708a10c2e58b8a37123a1b920b5c68102d6080a178c21f06390a567c7829485af188c7d942bd876a1a1a153c80d0d0d0a564068fa484eb3c6c79842699e3219d2131cf191e61002e005864a84833fa434642219fd2190210fcfe90c7d03e618d80f88423144c10041e186422daa050c0a116d907261b68262832b1a9433940b9918202e2010c0d1004102160428b6c831f254c1aa41818b4207820bfc21f16d902de41d80b682030c2c1204037832e0882006c00d006d03ee13a8b7081130b54178406580ca02245b686ac81972bbc3d58ac081830b4c0c9408d893619ba044c08901820196001821100ca023436086bf020102360328003011a2dcc3e08065011a2dcc1a78b25011201045b887ab16da000c1538055144a247c2438aef0ec61e6411b847f0dee20cc16b86650502027c0e487fd0c2e11041f780090c4e27b40c982e10922226c196408d8586107c044804116e21eac5b68003054e02ec512891f04d21d8c568819305a6063c14080cb016a1fd2044c7ab16d22b441b587e90fce2b0453c8a2f146224bc23487d880cb2db42e68b7100ca065418a406596d222843b28ad10f3e17c4512848715de1f9c3d9883708d220cc366406393ee0192019c3db0301000e5b68b7107760c8c07d847308ea000c2838b6d04362fdc3178b690066000c19180fb16da11cc23a82bd16e100ce5b989248007018c044803300c62db410d832301f62fdc250800316e102264928b728067029c5b84003864603ec5fb846316da086c2ce836d07e61d944518299035211cc23a8a3d061e2b441e48a6115260a543848203000600cc35081ff0cce026c2a1406396d20c8c07d846308e611d45fb8b7116da167410d82990352029c046827b0702026c26a817f05061b3c1e5806301ee0e642c5808901050c8e2058835162a101c20a83228817104c2058b731249102e205836d07fe2db207cc24101f10c8e5128322882b102c07d835716e1104e20580fb16d20d5c5b8440b8b9a03ea203c0fb16da) (q (ReplayFast.packedGroup 6 0x159c25a809510161f6c03b409596e62544336830b059d01de2b3855b16da0a6c10d8951087e02743848077126224b43c3830b03d101de42088bf01ba261c04887be805f2dcc5b6829b043619b44a88b1703aa065418b81c7123a0c2c2ea886704ee213c40f89db12d900863248b6c80172db41dd81c10b9e1a7c5b98b710f822bbc01787750016254c4a782a90536027421f85d500ee2dcc0058951001e2da2005ce1f0382173c017800b16d21a7c5b98aef113a1c044b68020801705340ac84a316e63aec5b885c901623a9c68182c91b1a0b54180800b0906195c3e08f0d1e6e3bdc7c38a25164a1b8c1b38a7f13260bbc191867f012a254444789691e461cb446982a704820c7410f8337139a3e6c4bb4095944a2dcc59286e305c205640a68107159a244c548877504562da434f89f716e21f04336889d13c210fc27884b5141e282449887870356240c20683ed04060fec04a81df03cd00be0e085cf0d3e2dcc5b887c10b3a086c577802f12a2254c4a782a90536027421f85d5131601dc0078b68805f00bc5b481c10b9e1a7c5b98aef113a1c044b6802080ef25b439587010dfe196c12e8227025900865b9869f113a1c3c4fb89e1125a24bc33689e714e60084007402f8d3e2dcc5b48a25164a1e64017895104ae1d741fe850d12da003a017cb730382173c5128109164a1a7c4fb8b710f8202c42dd85c315de19b42fc8753113a278421f81d5096a283c50489310a1a1e1c4b6802f109e22d4457836f11c201dc1548aad0a7621440c7870e80ef28245078b690b3a086c11b820b1702240c19a823d138e077c1b183610ff21b1c3eb83d1087614d4101837f10ce01da0e0c1c10775070e2308c050bd107060e08b6916e61f0432441c187762dc45b981c113ee2da434f859d043610fc14d809d062e0abc2ea878d10ce09dc427896d0e02279403a820483832da4324417191821e2c358416796d22b443ca894281bf0c345b6870701be22dc43381710f5a059c34d834703860704495423f81de0d0409f83268173283434f81a701720bca0a7c3dd0f6a1cf47868ef9029e03ec2e082d703020efc4e68689047e0caa110c2e901de0d0409f822086bb0f7412942fd96420bf2199c39110810cae199832b06390d061ee808c808f2dcc10488ef008d0c9e33f868506b90bc619382ef0e5a234c1cf89c301de3c543da87610d120904178834084c309841748ebb0e85088633f88d304410d7e3b0868904820c74178c21f09a20cda13acf1504ea234c53e8221939a0a9c110833705e10d7612088d30682273419b821e862704841368312847f3edc11f43459f6e16c2110cfb504410d0e7da84a6866f3ed411f43279d620c9a199cfbd0b5109067de824086573ef431e4269865609a2191c49b04d10c5634a865e84a70cac33741f994c63c0a00fc1f916d9006e00d801e83e7173412941958d5607ca089c51f022502162e78084804320ec0ca4015802a0082184c3a301b10bf64fe8acd0bb90bce419886a85db166c21f82f5013a1c24319411582e614ac08a427d84fa2a0216ec9fb07990b3e5b98b250af90ab6307863105590b3608f8781117101fe03f8b7284a711b4129410996e62c944a78108808f2dcc4fb85ff008e1f7a0fec6bb03f90ace2b3897716e103b65b48b6b16e62c943b2851b01da14da0d0c8b113ee0682144cb6d0536166c04e897100a20a22158c37b118a031a151cb6916e62b4459281a0852711b43ad4289842e0fda142c7ab0f86138a0d6c8b1035906865b9866d05ba068420b426585d60a3a027c2af009d096e17a8a6b07c60d7410142598c261bca129c30f0eb506b640a861b0359078e1ee83bc836f3e1c26881b680db34640328d9f1b1a2da4681806d07b6078a036cd8d1a32340c6cf806500da169a0c0cf0d07ba1cb20a7cf0d06e904de2908180804b37cc6818d8d05aa37946fd8b6d16d225cc057802504b2053c09b40339a3237cc68187711bb627545b68033056101b668c801900d9093e33387390dcd04b645e812c811302246fd42238f4e0b320fcc43f0e1227220f9c0dd1231057e150815e83cf1fe412941e581461d020f1c621143e0e9a0ddc8bd05421c1a0b7cf0d07ba09920aec6c713962dfa0aac57f0685054e34786e08287174c24c413f87ba0d32023c04716e5044e5778a3281ff26744ca89e481f322f438d4023885e1d2200fc01f004605aa070cb6d02e60a642cd8346811f26dc5b8405383220c3402980e1011d02c634f8a8d0c2a02c2034ca0d06d501162e68068804b093c6f28d031bf625cc1848025008903a615980998542034404c406988c601a2028c0d700a10316061800a81632bbc493811f129e02c2059c4bb0bc902c625d8a82814b1e5418a40a3809604fc091408581b60a12032cd9f1a062da46c6877100c9020602b853c80ff19a4104407b928e27dc4f280dd0d5d01964ea873100c901b619f85da80cb340c4ea873505fa079c0ae856080b72b4423d404d95a21e5456040458ac20bf201ec2c902a900ee02088ac801b0b8416f8765162a2072003c03b1262003451e8007082601945b4828103220c8c592892f008200f42e68bd10b8616ec2ab856316da0a6421c80dd009a21c41dc806d05c2141c0598b71080a2da414081910cee21c428a859f10de1cdc39380450cb501365b881f703ea) (ReplayFast.packedGroup 6 0x37cc6ed870b0b9228340428317023601ec3a18973136a11141f382970b66113401381ef05c901ee1748f3700f63be411f4075801e2da45b8803f001625744d6883910762374029805991ba2cd451282670a522194108890714921fda029c19116da086c14c852b0b3605cc070811500b202245b6829900a601d2044c9df058e1104132816a810f2db410d82990a56166c0b980e10dea1b8402c847102a6009c0d1803903ea06fc49540758b9e2db410d859b0dea1a3c06f403f807e01d2041c9fb0c3a0d4203ac927144a263a01fc019001e2dc45b4800b04922db42ce836d043606442ea844d055e013c40588bd004207fc01f836507aa0f6413e85c3002a2dfc1ca838f072d01ce5b681eb0baa113445e406f939a090419b821f0639003e00783ba8053103c014404f96da086c1b6859d003d013651e8a370436122a00ccaef144a0132007cb6d16d2003c3248019006f249c16e86a50d5202cc25d87a70a5224f410840298c4e1a5a00cc00b16da2da4007801900522dc40278aef144a1e64037893108ae14a43d38a53149a08444bf82150ef200dc18d406f96d22dc4005801900520abc28789d100e5013e10d880f0dea0ddc0274029801e0064014406d855e143c16f86490536092410d8195062e18dc18f8545063616442cb877f0e9d00a61338aef135a088c41d891d11ba051c5298a12803328942688f871c3e340c164803d05160d9c53f8ea7064a2da45b6800f0032192479b8d191b1a37cc0058b711d7617244c9802900da2db400c8b710536086c00586f5013a10fc10b843505d901b67cd863900de1d0c17482211df2020c33f868504820c7410f8337139a234c09f81f91542376c036406f9b3e340c3b8803d1be602bc12181fd011101a67cd899316da192479b821b0e860ba411f85b31df21de40434029801e2db4512879904362bbc59a89ad044620ec48e88dd058a241c0a38a4915120f7c3bc85e680332db40078b690c9201a45128b6d16d2003c3248a0d15de1e6400c893110ba00a455c401980162da400c806f16e2143c15789d100e72db410d836d0b3a027421f8709112a0044068820c80df2da45b6800f0c922bbc0378615124e10f4014823080df387c68182c9007a0a2c1b38a7f1d4e0c942688f87001e2da45b686490f823be479b801916e217246cf8d8d0ee237cc0058ebb132601bc5b68b710436002c2d9843f05ea0bb425c836506a501be7cd82210e8602bc6ed870a80572db410d85b3087e0bd417684b9005500a63d388568033003c506869f16d22db424682670c9221ac111400f96da003c0058b691c3e192400c8b7116da086c2d9859d06da027414d8b69087e175400f803f009600a409180d1117a0124433807300d6125c12881d280333cdc5b6809d04360a6c2ce898b0b660db468c83dd1e1a367c6818d8d0ee22da4164803d06ce29fc1458aef1be62dc475d80130b92052421f85d5134e007c1e58f9b0596006419f803f06ca012c01480e304860e9c09180dd01a222f412684f91542270c024886700d60ccc18a81f905d2073c09f8f1502de143c1cf8f87029d003e5b885c90d3e002c1ee8f0d1b3e340c6c6877116d2387c164803d06ce29fc1458aef16da086c124836d0b3a0f2403a85cf0b86039c0a4809d0142007c007880b1f360f8c00c803f0096081c121806f06521cac4b68ef9120212cc79b83dd1e1a3a9c13081811d76234c3a1839f01de3c543da835e81cf01d42e185cf00160db45b68b710b3a0f245b4824904361a7c5778a3701ce052414d809d0f76028400f843f1016262c16583e3007e012c103848f00de04ec3a4850908460d2411d40e7924e27ec26080e7150501d65b6859d00160db410d8b7116d204441ff829b013a01d4010411180160db45b68b710b3a0f2410d8b6904ce0a6c32486af062e02742ea80a1003e202c01081190222219c03a83e3007e01bc11388eb0af606fc1468393071a0cba083c219022d02c62e7882c813328940834095813210fc1578b6d089a1bbc2d981eb0b3a02743bc878d15de181446740878c0a01ea041c25312ae09a2005c00b077501de5b685b30b3a1de41bc8177010e020a017ca8b030900862ea89be80172db410d8b73164a2dc40058aef0cda16cc3bc802113ae26cc1448594804300845b6821b00160a6c2ce809d04661c245b8843f16e628940848b690c9200bc03b89310f322bbc2598f3713ee346470f85d5012a255412b8a2b0a4e089c21a8202812b3bdc2e48ea71a06363416a82c906ce29fc75d899305de0a2c1928f0d06462db42ce8b73164a2da433684f10ea612d404a80ef0e86376c01240959e1a3c5404a8f0d1e2a098c469843f0f0e096c7cd835f04ea1ed47c386090a1e240a04ac263078501de08f8864805f2da45b6829b062e086c5b882af16e610fc2ce809d005e251c0d980750f1900be0058b6d013a00842ce8b71087e387c6818d8d05aa0b24145836714fe2dcc3368b69043606540098ebb05360c5c3248f371be627dc15785c91a323bdc27886cb13ca3a9c4c389931e1a17543c682ef10ce113410b83231bb623ac0368f9b004a213c178881f03ca1b9a010cb73146e2da45778b7113ee01dc010879916da00bc2b380950566269c165830480ef2da45b88b7312a22c5c51b800b0cda190c2fc81d500421e645b6802f0ab6)))) (q (q (ReplayFast.packedGroup 6 0x27dc2e6875900062dcc0148a0b128e01f43368b25144a13c40078965135e260c40f802f0fed003e5778b730cda00d4001400b93ee003a004c10b023a043418f80a702b9000e0008009000601145b840038006086c5b64003801600245b58003054200040d485cd004e1c7c06b850511d60db45b6844d0b3a027417c81550bea1b3c2c180ab007213dc01184fe80730db40008009035217345b6844d0b3a027417c8155056e24a428c80228017002c5b587651162000400481a90b9a2dcc4fb866d05562c9410e853702be225c40f818705cd002e005859d16d9002e004800b000201145b8400b8002002c1878b7080172dac0008009000617345b6821b009e0db41f98b6903b20a0c427829903521d645b88357076a01cc1e480830016209448d80390a0a100c04d816906e5013e000804f061e2dc2027c00116d6002400185cd16d22db40d48b730cda27dc592821b0a06013c23984750375013e5b984f3036606d2004c00100121732023c79515de244427340098012007e5b6821b0f2a16745b588b100022b445128765035a011c5b5879515a206b45b688b10cda2c9404e829b0466078400f404796e60db421483f303ae298435086670a6e1e7404e88e2804311cc23a84ef01f1007e5b58765144a22c43368b250a6e21e41f7400980021734010800116e20c3c0048b7306da2db42ce8b690a06086c2a989d1003d00860008b71061e00245b98b6d16d2140c124819d063e086c2ce843f004204dc04e84750a2e1d22019cdf31bb634640328d03007a1c2c6c68b691b3e2dac1f58a1f00650026029800912aa0db44fb86ab16d619b4451881f0fde17b4592810907ca07c45234009800217345b6821b00a600045b8830f16da2dac028846300021aac5b58b6d0b3a0e140538047001200dc420882d07c215d4107835b0a09011e084800108da11d44fb86ab0bda2db4053804f164a2bbc3d589f70d5619b4451881f16da167400080c705621e4c35e85750f16083c3758505008e1ffa027c65b0882015c4fb86ab0bda076c3d5866d1146207c2b686bd141e063404c87511382013a02bc01b06e2027414d84e5027201da028c66d13ee00045b4850300a1014e029836d12aa2da45b58b7100022db42e6819d04360c3c33689f70a062c940da84f308ea0082029cb6916d62db410d8b710002173428189f70cda0c3c02884750041014610d8b69033a17342ce85e309e606cc2bd83090369011e1cd8046807f0c4c17f400180022daa014c9f7128e279200cc3e30571002605380ac800b282c0044001944a00040028831106623742ec4005800a289400088a30bb2121c06588dd14aa293c3308860800b00fc00088a305fa289400286ab15de1eac2ec84870bca006416182370ec61e64498892d11ba215c5b48b6d16e21e2c4e880b504920abc14d821b042a198449a80851446027c03e88c3117604ac14281ed09262c6c014809f130a0394473887b07e900a6014876d00a60b8416987fb03fe219c37687f709a6262402888de80a72db4122833902720504190403f80021aac00288a316e60424336806313ee251c4b68b2502f217e401f8ac70002228c17e8a25000a1eac3cc84470f16288a028c10511cd013e5b98b250471013615282fa806b289401a403f96e60264592814a806b2dcc5928a33082d001600087ab15de00fc002800116da16741bd80c705850016000800316da167435588a304361eac577866d00c625b41b7804d13ee00040018b6d0b3a1aac451821b0f562bbc498892f125a2dc43c580a7034e288c14f85fd087e027438480cd024e262c04880570406093c404800501a61e1c29382c1111e00d2026c84114861e143978877157a0e2c0878383093a02c4099844104be0954135851102c22da402e81cd03060cb429b8885030e1624403403f96e629e401bcb6d0f56228c497892d16e21e2c05381a714460a7c21f80cd009d009e11280d104dd006e14d8050801f1aa412c400180020294000803f16da2da4324803680172db41f1816902b608d2000c3bb00362da45b68b71055e003c0c480e90016000400d803f16d2173c5778b71001e2db4506869f0f8201345b68189055e0fc410d859d0e12084c313867901fe014a00dc3bb1d76002c007803f16e200045b4801b1f36173c5b6821b004e3be43e08094804f387c68182c91b1a0b541b38a7f1d4e264c5b885c905160c94007802709a23e1c01f80010b9e3cdc00582210e862bbc5128b6d04360a646f98e1f1bb61c2c4b9859d0dde027421f801113161024547897e80a72db42ce89970de1006e02a81910b76170c5b6821b053214ac0b980e10f46045400d816b0cba0f8c16c82eb03ee07ec14780fd095d009e1dd803f0002173c00589ad107220ec5b8895d11ba2174220800f141a01545b6831116d223744ae80dd00a60162012c68511a601ba000c3bb16da086c0058025004e2db401f8b69001e00940c4800b03222dc4157805f07e20004036892f123a26b2013cb6d0b0a1282012c0271a32002c007803f16e22da45b681d90532086c383819500ea021c75d84d11f0e387c68182c91b1a0b541458ea706ce29fc1928ddb0b922bbc0128068804f002c007803f16e22da45b681d90532086c383819500ea021c7cd8e1f1a060b246c682d506ce29fc7538ebb132613447c3828b064a) (ReplayFast.packedGroup 6 0x91c441892f001d004e14d843f013a1c244c581c504ba2762007c1510401000e0078b6d00060eec5b48281043602fc14d80bb04f22dc4004ca25083e219c06087d48007003c5b9801300061f04007801f07762da2001cb73164a2db470f80071b3e346405f829b0242000c140801f0872251c3d88b71033600245b88b73128e34640018041164a2b440dc89f7069623b416681ad0ea601fc49887f08013363400480250485004e0098b6900422dcc592879515a20072009cb7300421f041408b73004217145b68ef7001e387c0038d9f1a3202fc14d826d024200fc21c85b905161ec453f83291d7603ec0098b730042003c05f828116da0a6c21c87b1128e2c9448f8a5310b1004e7c38b6d16e2066c2e48ebb0536086c57784d10026115c753874301de00647cd859b0b661fcc21f87090972012c15d4021801e007c1dd8b68803f02fc5b88b6d0b3a086c14d809d0e1210fc0108233038a0e0400f40039be62db46cf8b691b16000c19e8156802b2db42ce821b00360fdc00a40258e6a062c2c040238b2a134c52484aa804302fc14d85d50c99006679b808d069a19fc012400f8b9a003c00c846308e611d42838021083e2db410d809316d21d9427684ef09ba0c64568827100860cc417083ab0a222a9a010c01908e611d42838463147a003c2e6800716e62c945b6821b01262da43b28b71061e1e5457784ef09ba220c56883ab04e611f4138817b122e010c170829f0cd616dc19880ed0206223c4a984d50f6e210c1078080803f149c40d401d96e6251c0d040198b9a00640d881af07ee0ffc5b640198b9a2db410d884d0535003e4938019001e2dc45b4819d16e6007c23984750039007e1878b690a060674020882104920a0420f85cd09e6145c08081c90a42019c054877f02c62dfc19d842d0f3605140248174801f00645b98b6d0852086c3b285cd052e16741b68079154e28f42398475001e1e84125850704e224fc3a6401d817a0c0a00cc01911e22c9400e8019108900765b480410a061e5c30b8acf11fd006623189f30b9a2db410d81b3019e1c6c0d881af0c21005605f81dc80272bbc2594011923a1f3a007c21b0126032446c400b803602fc14d87210baa10ac09280f50f6d00260cc833c800704846cf8b691b1617ac19e8922800300042e680010006003c2148b6c80072db4004800109de11d42398b7116d60044000800908da000c51e863915de2db4277875909ba086c23a847316e20c3c0078b6b0492002c04288bd0536008401382af027a154c24387d10a0a0fc410a80970116005446e82b50a8a189c3b68203014216941e3893b123608242c687230e7204aa008cb6911621d94568845b06de22f40108031090e1364381400b80120004277875909ba086c23a8473147a2dc4187800f16d6000c04288bd0536008401382af0f56121c28283f1055a085404b801510ae080405c88dd02560ad448386030e7e0742004c00116e2003c5b5800316da086c0168011001206a41ab8b690eca0154000835716d214941878aef00161e54114801d10321f8432e894502d20062004c009003e2da2005c003144a24ec0b34009803e003c5b8808516da0a6c0008a2500060674187850309e6044c008821b005a24ec2b08ddb1be6340c01e870b0592030c2dc8ebb1f36002c77c80c516d636340178d9f1a0636343b8800f16e202145b6829b043600040ce830f0a0613cc512800302260044016893b0ac206541648ddb018600f42dc8ebb1f3637cc0058ef9018a062c16d83a9002600245068c391a3200cc07d84f900560a5a004cb6b16da086c000819d004e2dc4157800f010a0c3c281851709e6148400481950492000c01680350596241c01184970b220f1c5bf843106b223440148419000600044af866113ca27ec423891b0b1a1cfc22c8389072615e2014c201044e121c01480f8806b2db410d800f15de0044001802d128a1de42d9402f8412208c11487670752004c0178a0d1872346401980fb09f20a5c0ca8001033a140c187800f16d6000c17b802b04de09dc1268db10d7606f41f1891a805f2dac001800f16da086c0168b71010a0654011829680573cdc6cf8001061e17242688f8700163be40078ddb16d6000c6818b1505ee088c3828e1f04de166441d83a71d4e23744e181070b7a27841ae813f0286189c33f88d3052a0af439e876d1f6210241a282d106860c740f181b680530fc44de40238006088c58a895d0c561c1441d886a80232dc4000800f061e00aa005c0010b9a2db4000800f085200045b8830f001e2dac0008011033a2da40058b6916da00040cf8b6b164a19b427783ab144a220c270876b05c22424078401196d62c94011866d001e00bc01488b10eca13a429b8b6d043a0a6c3ac896d16e2027421f859d014600440828232805f00041878b7080532da45b882af001e0214000850316d6000c4a3802f16d627dc336802916d900be0178a25164a000c4a3800101b2044c170841112d500be279847308ea141445e8215005e0e1446e8a42805f26845b6402984361d6440f8027909e228c47540238006003c5b880850f81003e5b58003001e2da4458879516e627dc4a382a2801f2dc45b5802316e22dac5b6800316e6036c00085cd128e07cc0ce89f70cda086c357854f0d56207c007402396da2dcc00081f3033a)) (q (ReplayFast.packedGroup 5 0xc51b80050f5615a400686d3034a2dc40308004800f2da43884005800e00145b4801e800f00145b48b710006088c51b89ad10762db446e87110f3214a443282110c320b84004400596e2001c0018223162a2bbc51b879507761d94568805b0b9a08bc497892d01aa08544b3883b00221f2c5b685a50016070c05b80130b9a001c0b68005073a011a009cb7308160f1404f881501d626ac25e400988ca064a002c1b1035e03cc3d04003800a000c00482c2800b2dc41878003014e1734004800500262bbc35c81290ed220cc41b401396d20a04124819d16da086c553827b0afe0a4414e855300750026002841f00062dc43d58aef16da02ec0cd8013077628942a9894d08ae2da43b187d10f220a04004876d076d004e5b88b6d000a02ec10d836d0b3a006c46c400f95a22c943b2834f114224bc46e878b0c1a05f4430400580062dcc0098947000a228c00c40058006121c5b6829b00062dcc3d5800f00262dc40cd80b515de00142cd821b14f2115c46e860d013e04ac050822d0262023a009c00f000e2bbc00280030f562dcc00b86b9003a00845b48013147a1174237872f041624b459284870f16095c37b8215060e219c0114013800e000c0078017000a2bbc00e802116d21ae43d58b6d16e600940038003001e005c0028aef003a00845b48b6d16e6130c0098a110c2e009c4a7895304ae1e2c25d84ac804f00145b98003002e001c0078aef003a1eac4608a6f125a1e2c31a4025964a2894243820b04ae1bdc41983070046065c0094023944a2da4020828111822bbc3d581cb074a185c4b183fd041214fc17140218d722bbc3b48171125a013200ec79914ee0df200bc00f16da000c00a800f0775005600a8b70801f00142e68003001e1ae44318b7105262da43b4848710661c0a007cb6d0436173400283f9084a0e043d080bf0b3611b42bb829b0bde027409a827f07ea05fc11680f7056e059427f4005800a003c5b48b6d0e21004e10d826b0a6100165b980130f822db40018b7316e2004c002894705362bbc3d5821b0b3a027400e898b1176221c5928a25129a08dc3028023165e106a009cb6d0536000c0038b73001e2dc40538aef0f56086c2ce843f013a262c00a86b91182005c12e810f025e24c400940158b3a0a6c5b4828115de1eac10d801d0f9a0054038806b0fc62532007c00316da086c5b98b71014e003c01083ba801f003c1dd4021947a0afc4508aef0f5617342778b25048e1c0c23488330c1a05f414384de803b167404e87f313160972007cb6d16e62dc4007800280331ae43c98a0d0c5a20c41aa886a801f1734577821b00c216742008a25090e) (q (ReplayFast.packedGroup 1 0xeec004c0050006001c5b98b6d16e20184111800916d21c42004caef001e091a003c005000628dc00385d905ee00da003cb6d000e2dc4187841f16da) (ReplayFast.packedGroup 0 0x5b5800116e210140018005000e2dcc30f800900162db446280148017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008004000004080002000000000080000008020000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008004000004080002000000000080000008020000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008004000004080002000000000080000008020000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 77, 87, 115, 157, 175, 182, 206, 219, 229, 231, 235, 250] 0x40008a008004000004080002000000000080000008020000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

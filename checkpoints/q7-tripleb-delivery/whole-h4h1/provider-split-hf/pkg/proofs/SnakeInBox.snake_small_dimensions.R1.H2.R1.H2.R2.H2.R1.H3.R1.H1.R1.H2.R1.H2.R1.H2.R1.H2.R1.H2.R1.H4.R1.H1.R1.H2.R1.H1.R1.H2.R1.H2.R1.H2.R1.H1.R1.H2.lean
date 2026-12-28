import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1161a7) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x103175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239471865)) (.fork (leaf 0x14224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b806)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758730c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3cc728e3)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb5563234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c678c7)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x19e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd159b244)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1101f7)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb4561234)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718c3)) (.fork (leaf 0x11218d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xbd5732e4)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744681d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x121812)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x16a2744a815) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc8589310)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb6565234)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc4782f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbf57723a)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1d239c728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xce595242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1161e3)) (.fork (leaf 0x11318f) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17626c4581b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xca58d240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 48 1 4 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239464869)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d86d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c336)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a804)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x17a2b45282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da39471865)) (.fork (leaf 0x16224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2844e895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c54869)) (.fork (leaf 0x114197) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda19416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x122814)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be27c4d897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845)) (.fork (leaf 0x17a2d452895) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c48851)) (.fork (leaf 0xf61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x16a25449815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11d88a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x111195) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43d875) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x1408d0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c244)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132834))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4d62234)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x11318d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x121892)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1141dd)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120810)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x12681c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd0d9a244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d638c658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758723e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbfd782ee)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21e434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394718a5)) (.fork (leaf 0x12223c46889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x6d05a)) (.fork (leaf 0x17a2b45288d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43a86d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd259d338)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8cc79c43f3956618545a086168303060455a43f1831e06f410843ef90ea21dc56743ed87a22c2c1e941e19a66078469a43eb90ce2d84432437386e62af21f4c3fb16220ff21f3c9f107bb28441edc80913b50f6611984ea8793128c56143c384220de43f0886c80fb01f42cb8abc877f2b041e683d50122101c10743bb956a044c2348176875311a423586de874f2ae453b8732874b044c1fa43a3956a19cc36f43a1861e0c2c107417b82f62ad21cac74d06f10dee4348b5f10d90de643c887304210dde1c7837589a2127a1b7c8e506dd0dce0ff88b506df23a4108436d9572135404281d086d7135424f435b911e224c10641ff957a22c40ff88b486a72ac41ae82b580ee0322159c2b3056a083a19fcf591ed1099e1338d94865f099c6c9432b84ce3642194c2671b1d0c9e1338d8c84a30944655432384a232a217cc251194d0bd61288ca485e709446514117822e3272178c11719350b6608b8c9885a3045c64b42c7822e325212ac25518fd0b0e12a8c7c8583095463d42bd84aa31e215dc25518ed0ade0058c6e856309ac60e42ad84d6306a154c26b18310a9e1358c16854704845fd426184c22faa150c26117d109961328bdc850309945ed4257979a0a0412b8bbe85370a045dd4299955e1fb2148caaf0cf90a3e557867a851b2aac331428595561502044caad011109f655a86e7166a1b92133cd890002362a0bbc1771569097e4aa8957041909765f98bf504b3165455b40878b5e021c55c425598e6088c63a41179922324c08ac1150cf2045c55c4115822a2ad2129cc8115ea320a128cc9f044e3282127c5d71575048e6308c5f186e2bc461c400b8016313462e400b850a048c1358c1f04b630441338c0104c22fc4129825104aa096412e824f00163d9c7b28b808017002c5c7424f849e2e7212ec25d174d096612c8bb484ab09545e2425184a22f52129c25f17c5048e135825b024209841328c33186a308c60e8c0d181e30145fe8beb17ba09f412b8253177a2efc5dc8bad02462eaa13ecbcd04fa2f22142c26b04b604846248c4b186e30e41418c2f183a303c5fd8bf315d22fd2141cc39186e30845778c2285030a045d4821317550a061298bac84fb1824559426b9826089460a425b8242099c5ff412184d609f412d825704a62f3c5e88bc9177a2efc5dc8bad02422eaa13ec26517bd09ae1308bec84cf099c132825f17c1099e1308bee84cb2f5c0018bd884c32f9410b8be684bf094412d8bd284a309541288bc284ab096412a8bb284b3097412c8ba484bb097412f8f651ec62dfa12fc00b171909761278b9a84b7094412b8bc084a309541288bb084ab096412a8ba284b3096412d8f631ec22df212dc00b171509661278b9884af09441298bae84a309541288ba084ab095412b8f611ebe2dea12bc00b171109561278b9684a709445cf825304aa3d747ad8b7684ab002c5c24253849e2e4a128c25104a63d7c7ae8b7884a7002c5c34251972a093e5568b9080172aa45c1400980122cb4005424d80122cac005423380122ca4005423180122c9c005422d80122c74005400780122c1c0054005800a2b7c0034227800a2b740034225800a2b6c0034003800a2b64003400180022b5c001422380022b54001421780022b4c001421380022b440014211955e2aac565420f955a2aa4564420d95562abc563420995522ab456242079546002a102ca990015080e545800a8403288c00541ff8ff6001a0fec7f9000d07ee3fa800683df1fcc00341ed8fe2001a0f1c7bf0005072e3dd8002838b1ee400141c18f6e000a0dfc691000d06f6346800683771a2c00341b58d0e001a0d9c685000d06c634180068353192c00141938c86000a0c8c5c5000d063e2e1800683071704003416f8b7a001a0b6c5bb000d05a62dc800682c316dc003415f8b6a001a0acc57d0005052e2bd8002829315e400141438aea000a0a0c571000d04fe2b78006827715b400341318ad6001a093c567000d04962b08006824714a400141218a4e000a08fc0070a4a001208ec0070a46001208dc0070a42001208cc0070a3e0012083c0070a3a0012082c0070a360012081c0030a2e0002080c0030a2a000207fc0030a26000207ac0030a220002078c0030a1e0002077c50b001103b6283800881d713fc00440e989ce0022073c4e300110396270800881a711fc00440c588f60022061c379001103061bb8008817f0dcc00440b984ba0012056c259000902ae12a80048143094c002409f849a001204ec2130001026e10480088133081c004409783fa002204ac1270009024e092800481230484002408f823e0012046c11d0009020608d800480f30464002407181e20002037c0ed000101b6074800080d7039c0004069813e0012032c09d0009018e04d800480c30264002405f812e001202ec0950009016e049800480b3023c0024057811a001202ac0710001014e037800080a301ac000404f80d2000201fc063000900e603080048063017c002402f80ba0012016c05b000900ae02c800480530154002402780620002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17d655b871916761c5a094c227081204240c280fb025117262c882250eae24042e440098f56002450b89251549128e2518ac287db0fb456045f38dc62ad224fc49f1585129e2538ac28be31ce455c45ef8e6a2ae22f6c715156d17a63898ab68bc71cdc55c45e18dca2ad2170c2e1157908ce1198a948a0b0014402424d849a1412066c0cd15610d161a28abe8bbf0d0c55f45d786822afa2e6c5ed1561172e3b48aba8b8f1d9455d45c5844a17222e1c8b7157917064598abc852304541484089810e02222dfc001042916f645a8abc8b7708b449943cd879a2b022dcc22301e50b8e1718abc85d30ba455e45b7844e1a5a241c21700e5031e0638ab081a3034455840c981922ac2065c0cb1561033e0678ab08067084c019417d82fa2ad21eac3d515810f2e1e58ac087a30f4456043cf879e2b021e9c3d3158108c61138128841708c4241417982f22ad2033c00300cd07560ea8ab883af075c55c41d383a62ae2003c007041507660ec8ab88b6b093454e45b380122a922d8c76b157516be3888ab68b5728dc56144a189422b0a2d1c61b156515fe10b857e8b3f187c559459b8c2a2aca2ccc61d1565165e30b8ab28a1b1db455d44138c322aca206c76315750b06004850c855310342098acc84cb0b041548c6918d6048c2cb82a918d2048c62f8c6118d618ac6278c53187a0994610824f1845165e5588c4d18a630f413285959842308c053c0a7157d0aa662682a88b1f136408982528b1733843778ce287130e24104458791f22404567455d8aba2f2a154c2a918ad109e2138f2c8b0b109c795425d84ba2fda295c52b180d160e55e87d5121e22c22bdcab70b2215ea297c9db092e209c297457d8dc22ad22bdcab70e861c522bcc47108be2b322bbcd330e8e34d22bace4911d6392a2b9c6fb034208442b8c005041d15be6b7826b1ad915b66a08d431a6634d46938b051a3d15ae6fc887b1bf515a647d8ace8acf1ccc55c433b957e0cec57683448acb1e7c3b1456384920ffa2b0c11307f9157e55c84d9010607422acc5591565149e55b8ac3146e1c7438a43a786f2149c108417f82fe2ad21bac34116260cea184c8e711c62b3a15fc37515850ade560822b09660f32156c4d903a10a8e55c85ad074d0a0e237812f087d09ae55d87a51565096e2d6861484ab2ad433b84c684a711d427e4251842614ba090c80913d6211204ecab70e322d2c38a407180e202741044117861a0c2456640a99bf20afc6fd400b84a6157c128811704c2323c12a82ad0546002c090825b04d631bc6388283056e308c6108c6118be2fcc5fa80a90bbe2ac215bcbfb181e0adc6118c61180a17ec55942b7983a302c60d8c31188a313462c42a3854630ac15b812318810ab615b8123055a311462d800b18e1157e6578cb884a7332c664855f04a632ea2afc26119160bc419182c3995e32da130c2c30abe0aa462d8261055a311a2afcc6d0552313462b42a984c2310c620828304cb095c613426184ae0a8c61642578552157c2b0826104ca157412b456184ba2fe22afc52b181115765598bc70ab22f222adcd7b000e35f22a3cdb5000a36da2a2cdc3101a37122a0cab31d0a249c74344b59dfa27cc77f4427884e3ca427d8f26884f2b042138f29096a3c9a213c427158514f67a4824d1e950ac67a880091ea50ab61518c31056214ac12d8c0c85470ab429e825d054514f62958c0a84bb2fcc55b8bf504ba01f455845339b52092c6d341d183a22ae2296c65f0e2114ae6018087180914a66f98e071c1237e46fd8ded16323792293c7cf108914964858907159d148e25a8a27094d14863a1874106f1147600082690a39147e2a682108a3b087c10a451b8e2e2ada20ecedb083a3b7228cc6810a2f24a43f7451586fe102c1fc451387460832288cab714961c4a208cedb08223b720a0cab50dc606cc0a082108a1f2acc0b681910c2d142e165874f07dd14264578abc8347068c56641b3956a131c0d986e285971d4c3ab8378858b0b2c162820e8a0f2ad43d38671098d140e6998d350eb62ada280ce491c960c444818abc83b7076c55c44b5896a13ec56044a5894a2b0a27fc79f0c2913f612483f4837724fc4a0820c83632ad40d881bb0dc113ee52e8ab689f3189410844f78ef21df45588043019513ae4098815041913a62038409041d0e761cf839d0411139e4938ab289cb2af445a8b5b116d0586559861902c21852040c081012a0fea271c8b11579138676d89af1db9137647f89050421134e47f88fb120a084437a8ace899b03ec1f644c78dbe2ad2260cac1081203ec1e844bf9582102407d83d2897308fc20384b787fe2be41fc449d9572042c0f281d283d734cc0f58d34884f3c9c7948427149a2af224ccaf702f9125e4a6894b041912566738cfa8923168439b448f9666187a244cabb0ed9121e45c8abc89031fac50a83ea88ff0dfc220441f883e2b3223ecab503022be40bd447b9e2208c478943119c920c447254087810e2aca23cce1b1c6111b6749822d1d291136799844c88c70e3c24f445d8e762ae2227c385094110962128f3c889b109479d42e585ca2af2220c4b3094d08be1178440888b1d0439d44418fb22b0221ec9270aae0fca21dc4b309450b9e19e8abe85cb0b9458582e6886f28444ed442b9db6102c76e44279e4e12f479444259e6e) (ReplayFast.packedGroup 6 0x1c662a78a1110d51c5e4f88715907e2d5c42047138a9e284443444818aae1202388c7430bc51c3e1bc82110fa20482386c7e104211c2e201846107f916963a185a50bc51c265598921156616b42ab859a8a6314c41284707957219b43a085f08507111c14146ef957a1f5452d84e2897b297c25e8abc8d970dec36546c38d862ae22c1cabd14b6160a244c7770911075e05180a5041107560ea8af703ad1ba605180a50d4d1b9e0d381a50d351b96360817e8dc719bc2f846e1941a16ca36fc25f04a11b76558803d01be032a36dc15115e6055a36cc0e301c22b32369ca5b156d1b4655a8a1504a914d629a82508d9f04cc10441ef90ca21a40f781408a6f14dc12846cd87060e04104439b92b20e6c56146cb822613642c7886d10d2092c23b83f4888b2ae433784448d9308441bc87e310dd1b1e32e85e88d8716843a1845d169e178a24ccab50d820eea12cc25915610e2613585ca83b72ae40ec8aeb03b505ee55a849902f50e1e1c383888d8307dc0fc8acc8d7f01ec17246bd807a13a235dc0870b520bfa35cc21d0b7d1ade01b80a5025a00ca35ac2450b7d11fe23f8ac280db01b4035849e8d672b0c26a849f0d63069c0d282088d5f08842df46ad84d61032355c7970ee2172a354c1f50b95043608685b88d4f0e641cb82088d4b053457e814e8d4706140c4820e89f712cc25444bd89f612f456046a1808206240a9469f958624f234ec5d90afd0d861b0890f15791a6e13b827904111a664a2894704191a5e72b8e59062238f470f8e288d2b2aec3bb85b08d27101426483fe81a32ac40688ae701951a4655880d90d1f01ec066468d9d6e3b42345ceb71d950ca67538e7b06511a267278e648d0f14cc71f467f9c4a38fa322ce251c7118ee6ff8e1285430a846f446399baa37a22adcdd51bdd15162ad85448c6b34e46a646299a72354a313c5dd1a4518966868d228c3f343469445738ae633ea30eccbf19b10aee15d8cd28adf32fc66945478a8e18ec72845478a6618e471d45338a6618d47134533864e18a470a432785a215bc70042d18542151c6f542a18a660a8416883271b3d14ce2998dd68543186c15086271ac9186e30c86251a9d186630b861f1a75185e2ee861d1a4917762ee861b1a1d17762b9861919f915ce179861719d10bce15d82f319a914f62ee856515650aee16382bb1981137e37981990ae512d655d879f0bb61d8a23dca9715090dc654b867e81170dc404541ad89be06b212bc2570c890a0612b8c53050214f463342c784ae0b1c25a8c54884f11ec213464188f6190231ec63d0c811a1676c8eec8d073b5c77646819db23baa33eced71dd519ee7578ec48cf33abc76146739ce20cba335ce471cb919a67228e5c8ccf391c72d46639c8a396a330ce1b1c65197e6fa8e0a8cb337dc70546579bee383232ac2f91bc1099e6ac82668ca7356c13346519a623512327cd2f1a8919366988d468c97340c68c46499a0a346a005c00b19e9191e0058cf28c8b314c16342578c8a095c6144645984a30fa158cf4105610c8e79f82b085e33d047a242c39e7e3d12130c26119b90a6e1308cda801709840058cde84cb0a6c66142618c8a0b0c19182f104ca098464646458536331a321c29b19890ac67a182b0884b3cd421244279e4a109a320cf23084d161679085848c7f3c7c2c2447b9df611ea31ecef908f5157677b855c8a833bd42ae452b9de214aa197ce83065d0cae740832a88db39fc23685411d1911b62368e9a8c7738dc31cce230c6b3844314cdfd0adf379c2a3c5331ba50be66d282f885eb368c17a42d99b420b622a2cd9d05a114ce19385450a8e366c2998daa8a8f151c6dc45458a8a371a133cd6b04cd0af66b482bc854f359c153455b9ac60a82193c627064e156c6b0856f1ae1156e2ad8d7e8c4f352c312cd370c3f348430ecd0b0c3733e430ccce50c2f3344179c2bb19790b1e6328280857714f430b82f3058e321463182ba8c2f32bc658453d98a212d66128c3a84bb2ee412e433f976e0972158c33f056214f47a742b185623d5a19fc33f096a14f47a644b585623d5223dc47b1e1e12d4782447b88f63c622aec55d1e1a12d4781455d88f63c5a295c52b1e1612d4780452b88f63c52197c32f0a823a42197c46d1d3d0cae19585411d1d0cae2368e9c86530ca42a08e8a865311b474c42f985f20ca42998db28653151c6e042f98a8a373a17ac2f505f214cc6d842f98a8e36fa17ac5451b990b6616c82f50a6636ba17ac5471b790b662a28dca85a30b4416c85331b590b662a38dba85a315146e4426784ce0b442b78d7885a3156c6c342bd865e0af42b78d76857b156c6c242a786560a9c2b78d74854f156c6c142a186520a842b78d728543156c6c0429b85360be41328c8905b10a6e6578cb485030a0417a82d1057a321a140ccaf19650976153852b04ba0a84140829b0ab918563308ab68a33249c55944d39206134a147c1151346092c1478519053115a67248e4b0a0215a22b1c9f107b5139e2678562899b139c1a040f384460e0c07b80f2887710ec5614073842e0214039421f9582102426642158002087c1c082148c27085c03b80728c1b2484559460794e629dc53c83a5157110f621e8ab286ef0ddc56146038de606646308c5f0c6218ac2b980d9156118061808b11060517de02c806505fd))) (q (ReplayFast.packedGroup 6 0xff2171cabd04522af41748ae705c508b61168ace90c31e6c2b34259920608ca03ec07d04b1217e3e68003041d2176001831b041d216608783f490af215c55d4097812e045a42bc7990d2903e655b80f901ee16bc5248ac090ab03f40a9477d8eee1df40a8461581f610241eb40fd81fa185456048538ad6380a02ec0c900ba032a311cce119c606640d0820e89f3188c27c408f829e023c0a847af822a19dc1fc47a18aae104a3aec2450d711d5e05c820e8c270214309444f958612cc22747279d8e19f431e84251da63b9c2a0863f089a1f6a392cc4d024519e655a8109030a05f2339c2270421165655f8343162e0d0219fc595067e1eba2cacac1067e3b5434287f50e490b1e2e7850c84cb14fc5588595199a099466b8ab50f4230e46758ced19c2338c2b78603058d0cae19f87570e4e37cc32b84790cc619cc33c875d1d7e3ab41958e6d1cae390471685291c311cc619f87570e4e382470c8e030e61213e29f8ccf156a32ec3c5826519ae33aa426c33f0eb9212e19f872490931d5c33943298e4e1d5c194452b867e14aa236c75708d9190e29f86428a8b1d4c2a242d98ea60b6230cc53f04ba18646a942f58ea60bd232ac7530ca90a6e29f829a908f14fc13242618a7e0982299c25d0ea614fc2998e3885a314fc3a9825d05a10a8612e853f0ea60a82313c53f04ba189a30bc53f04ba185a193c25d0a7e1d4c1938e128577097429f82ba8c3714fc12e861a9077097429f86191a9915ce29f825d0ae50bce29f825d05e5048e29f825d0245177629f825d0bba34a2325c00b0c95192600586488d0f14fc3a9825d0d0d18f619f863c884f0cfc2134641867e19022aec33f0ab9150619f85408cf71c9c33d48398e4e19e2419c75706550cbe3ab8e73065d20b63938eaa90571c9c75645d38ba6175410647d7922216d2117c7d7045e2af2412c5d30baa097a40fc1110b7120661048817848a0bf2402c7791009205655d84b50f3e08342ec840c805f053c01781548acb159455d41d982260762409c56d1a0e3442405c7590eaa0842403c24905f920163cf876e9007033c57080cc900317045ab85bc8ff71fec055820e8fff2af41d082e48ffb155c50a88648ff70c5418e8acc80fb01f455b426f84d209bc1044341957e0d3c1a0437586ea2afa3fccc610c56317a2e8cc21184616542e88ab089232af4710831109211fde55c84d90226074a3facee71dd213847638ece8fe73b6c3e68edc8fe3044c0bf4343957e0d3c1a147ef867e3b540b786850c8215043f6c4250c7e11343ed47e9957e1464266834501461a6a3adc80710160832323cabf04da0d4419e400b8a7e191c005878b1999002e14d800a8e4f3a841cd453f990214fc64080fd190514fe560861519050cfe78487270f79097612e87a1156214fc19f47538ea61d6c55e47579cee39d43ab87df92262ac23edcf4705611f6602c805701991f4e2c58cba8fa32b0c267847e8f9b26fc4de821088ef11dc23489da8f9721ac0d983788f8f09241b383048b4b169455c462f94ee2a0425342478b7e18bc1238a1110c91cd639a8abe8f8b168c092859a8f872b0c53b85aa8e232ae42d087108f832ad4508855703dd00d655986230b42168a019c035009200ca3a2c3670a320de43a286c88f7f11a421f47bd94222ad2363cab70e821b1a3ddcab70e82197428d47b9844218ba3dbca110aae21920dec5af037a17b2317c2430b7d0fce559854d07e500ee01d8032826304fc09885cc87e72acc2d683f28c5b18bc3168ace8f6b2afc13987b386ce0cea3d8c3f507fa08fc049820e8e63385c7178e410e610ae615c820e80ff1344254407580fe01d20b4c169031e165a375c6eb04210bbe17782ed096d1ebe76a86850e4a05be2158ee682bf05bc0af85968f5b3b3c77147ab821210241f447a9956e1d0c2c882808f4b12ec12644919c5238f47294281956e17a45a385ec84af2ae41bc85210921048e12b812305010ef61de83fc8f430cfc022825c8bef37646f6402d819a03242fb802d041d1e5676d89bf1db91e3e066802d01911e3655e807b061e0b923c5cce1031a338a3c4ce490642392a3c3c20f0d4600f436d47138e6e21e438947858b762b3a3c0c3f9161e0ff23bfc2c306451dd626d84cf0b5517866848d10837f2ad455c866d0bc206fc22e44dd9c92137472547739036138a3b6c0db041d06d62f181b50acd060e243818309c51dae12283f48ed311dc55a44c9899210141fc476784ea09c4104476592d216ba3b1c86916ba21aa3b0c54d10d11d7e67086f319c51d76763842b0cfa3b4c77387248eb7365c1178d988eaf39d41b08e768ea7365c3eb8d988e43101439047519a661d5469a42a394ee16b415181b50bc51d1628c837b0a9a2aca398c66b0d2e19cc736867906561cc239fc73f0e891d3e28c88690aae2aca371cab90e821b8a3a6c7d502411d2e03e8593019103666308c5f01b21d2606f820e8417091425b4195832a082a3a2c745159d1cee7208e5680eb01d42414739809a1ada39bc37904221f844374735869e0b9a399c7430bd11cc633e8ead0e4a3afc395ced31dcd1ca63f58a0910dd1c9e78384771e111c9631e8541084a18fc161844d06451c862018acc8e3f1d0c108471d822a0fd238dcabf0bae2c5417347199a22349a389c71316ba1c6238bc53b0e2d) (q (ReplayFast.packedGroup 6 0x275e1ea83df094d0e56285839507dd0fc629c83f10ec5275656184a7160612824e9c5cf09f217e21b9c1bd06e5273e55a879f0aa2131a38fc7410e3d16e607b85b8925717b42fa84bd125523ee47d84c6939b03f42d7432792421eda168ccf71c1e2664168863b11460c9a3f6c9b70c821fb23e6c937044a1f324e4c4d910cd271e2ab816103dd271655a8557142217ca2a4c5490a61270e31482a69383010c4dfc0f7015b114c0a7406580ca00fc05649b98736125c1fa48a3914637924dbcf2f09b63cc2324ccf71a0219224dacd2d083d26ce3cf876e83d31d1c0f48ab8821b03dc0864509957a1f3c28449b19572347c6958812935f2b0c25984a093572b0c26a897f958625fc24f40398072083a4d4c87d1da51b3e56184d5087504d609a86ce934f18d42a249a5958208ac25983d493471f8c435430386062bac18249a19a66079469a499f957e177c58b85d6933b229c06c86a301f6054a4cdc725133330840538c22931b344c693892e9317155c49088709313355c7038975130f1e446f84509957a24342c98508889f12cc1c2844f1606129a4c2c4f5157d203e40788110419260e1048981810a0bf24bfcb2109492166353824910b119ce18d88ff0ce5210e0228043108525f6560820f04520efa162cdf9058a37ea4bdce070a5237e46fd888b1bb222040cf8979854e34f46a844179bf2105c6fd48fb928e23ea4bbc8ab1d7523ee27487ae857b03dc1e6406185c2018417440f3822203ca153c82b054d099e415864d1a5a099c6a086551aaa197c15e84790f22198c6f888b11c0e19f470c88fb10951516415854492eb20ac15e46539056194a4b9c82b04cd0b4641582d0854320ac150432790560c9a4b8cac109660dfc1ea496f957a292c271496b85fa0bfc1b4811687db2b0410480f707d925a626c808305fd19ce339820e87db2b0436684e907d915fe03e857e8b9b1e7c2f94237846e16fa1f8c5ed0b5e173409283f092c70c0417f8519049621ba4b0c4ad0962062a046c24909ce02341fa4959896209324a9cab1007a03424a8c1130801253e2ac855102ed251e182805b05f9251655a8557098d1f6e7148e430cd622c433e863d084a1f6c226863f0a823b9c769887d117a250e72b8697127715d471a45e19a82107c2bb85e092731e2426e800309d114ee1bc83a70a761c5249bc4190836083a499c9f312c60e6c1e6480b90162ada37fcce10dfe338a498c751156d06ce55a85570f3e06ca445cdf9111637ea497cd3f1a0e1892496ceb11d75217e20d885e8e131c243d38ab285730f9476340a99bf237ec05482b8925703f41e6485f8832217a048c09107a9219e089886692531da45048910924f11d4488482b9abe07d46ae4261905609842ea8cd684c3098467745d599c2338c6678b01199914d62ea853492372adc525859301fa1de42d7491989ea1cd2318c6310c6e084248bcab10b9e2aca48ac93d1581244e3f2855304190ad6558820903ae0ad211cc2390b7d244626883a4921317642ed820c8317062c0c38acc9207094c23a8249163e0fda014c029007205e247dce2d1dce23d67208ed311e3395c45e887c91db32ec30e8ceb19da1e2c666856e91d7268476348e3956a155c47148e78f36173c2d148e59ca639542ba8e350c89238e55a87a704a92126771855c8ca31e6c206464d8ca219346998d351a56347c5828d1c907317642ed825e8ba32acc62685d1024520ce2a987628cf7212433d432f865e19ea16cc32f10710a9e15382d885370a6c677482b84c233c233dc82b0cf511b64158ec085f311b47278e6a85eb0bd43a982f91bc520b617a8dde8f230bd46ee446d88da20b237cce6f10651bd61888abd09ba1be437a85688ed328643b441f5956e1e440fa8ab091c31ddc2e3469982061a62402c5cf10091ee613887b8917f243445f42c795761e7c16348dd957e0d9c13185de85470a8c55c48d387021ee23a7c3670e9d12262448aba8d571aac55d469d8b121a72220c949158624d44a7844115811abe1c082450d5d15862688560882f2204162888b0ce5104676d8edd0822105a400c801157916761c082450a3916062ce85810d391876321861c8d1f1a3c55848cf8faa27ac41e48cd949616aa465ca770b5523262df8208917f164c45f48c58a72210a461c39d0b7d22fe3ea8a5b117522f6736883291732b0c4ab48b78aae131a3e1c7c3158522d655a879903dd1f0e4488a4b0f8522ce52c85b4849f0e2c1c68208814f029c1278ab09163212441c48af85e615cc24a878b199913867588ac10d1a3ba432084250fb6113431f855d1dc63b942708ec70d1522b672988ab905a39a423646ed936e3b720eac1d515711bae37686ea91531e6c3b748a78042007c06c8ab10ff22aca3facac11d623aec76a86850c7a10943ed844d0c7e1fd42a048a58f362aca451cdf9163237ea344c6890651223e3cc85b0911b155c4344889957610345a185b08bdf2d342f744bd897a2ada443c40902161e02401c8031561221639080d701ba13a2056c0ad041d220e55c8d1d0aee15b66938d3c83d707ac0f08acc81430fd405083fc883f350c2b68d1d1a4d087610e828a882f105c566441d9db63b7420e841e833f34cc4058d348337066c0cf8acc90ff395c7738e6d1da620cc43ec82b1d7d21d6088878090cf11a41fa486388d2) (ReplayFast.packedGroup 6 0x27746f68a2b8cc2298428948199032091419985be85a32ad4667878b05a1264e1a585de8af307ec4574319917a22ac197833e862733846718623033a0c4c18c8578928b2b0422983510086098c26082b3051500ee137803a8e4f198c72087269037014413746ef956a155c457881b0f95138e1a88043106220dc3a584e2887b1bbc182843d05fd22fe2c185d690472ad43d38944903b1c941e746ef8dde2c6c45f4603892a180c67147cf98c2317c52e80d88e8b109c29584250b0a0bc422682b08a272b04759842b14550f3e56083d515e60f3a220c591120a20020c1c94b126a2b044d581a709aa2ad43cf85570746131c0c181b30b021d1455a85570f3e1a742c080870f9d060e2898a1d0426093c220899313aa22bc3e584bd104620740c14ad7897a12cc27147cf8f9e1f2a56ac7670f652b4e190878695a3252c509424d88a212bc1aa81f30499273e55a8677158a273c24b410d82560432565c0431593114c1a8826f05150db60958209034e0db2328c9090ca10e560528394958f01ec1074ac58b4e1a7240dc81b1042060a557c56b1c052ab62b58a36955715dc68f46039976180a002c0050c610e560eb824f07291fe661b8ab119762acc62687f909c12aa6095839480e32b0c4d586b3034e01c2553c05101912a963ed8e41115619ac34b8ebb11622a8e45e887d0fdd2a860fa89c0953f11b47694a9d8b9e2aca54dc4eb14e10f2e1e88b21079521366fc8dfb111621323fec7e70ff92a6655a8ccf0f16185a528ccbb156a333c3c58a5090a7214c4f14a979bda2982071cc6101c6317a54ac8a51527029c2064a91814e1032547c6a303160d8c4a349458ce2251218fc317063e2b3251acde50ad628d203cc0790f0102b602180ac951b045c1824a8b8692066e01e819b02992a2606d88848c071254270860319c11c9e72b88b1117a21f43934a8787c20f7c2048a24887b021c21e4a85957e0d44374833c9503395c71488bd1c7a0cbc456833e94f335544ba49379db624dc76e4a758ef2172a40bc4cf102e0822539cceb13bd29c64ed8b6e922b114c48a4a6d9d6238d4720866b11622b0471486971c7a22f4758853f10fa3b6c76e87950fea106c533c6f31159299626f8ce294c3380c4f14a5f98c2317c06c88ff14bb089c318466f9a7a19ba528c56f09291ece3d98abe907b0114021883c935b39247258849063e0c5c0cd43a7921a0e9a337cded1aa20a9c6ec42c593c60b1470145b78cde26b432e87410b6d293e62684e0949b12546894a499266276a523c79f116d291624a86249487392472587890ce500d62d08034948316142264673920a19ca51fc625134d28f671e8a3b9c06278c71440d3818a034c0aa4a3999c2338c311822509f128de71a8d2b0bc235544ba87911a4e34f432c8df11aa2381c15389dd1bb2198451acded0e6128ce55d8a2f8f322222515ce351c5e288a514cd51054d289e24a8d131a4d289618289470ead288e720866b0d2e22c445e867d10fa3b4c773883f8a821fb2120c2410b7d186e30d85448e571cac42547cf84960bf21d3c379074d141629c883e86df0dbc39b821106f22d743e78504867b0cf455f47cd9db61f3476e4a218a9e17ca3edce2b1c7a23943ed8e52943f12ac392818b03e2054250ec909041a154c128476d81aa1db250dc5250ef627bc2da49ed8bda17a40fa89ec872b069408642cb85960e5250cc777156d284e4848564941f0834505c5a90d3928164848160940718e431d41ed83f607b424348e991d22002500c4eb13b1113e2278ac28a5b2adc52d852c939b34cc0f48d3492470f541e884bd13992176666885d156902de55d80b7156e1de41638ab2816f02dc55a485d85761f4a37dc67d10fa1bea377c5930ddd108e458867c816f108c2168433086a10bc3df40b5816e02d2424c789041e0c6e724831b1c951f4e24a87d309c116ce49185b2816b02d40a746fb9da63aec7738ecf10921fb2379ce491c961e2442e84dc89f31bcc37d8210806b047408d84f90b3e2ccc01a49fd824a04ec2f943a78e2a14e41d347e38fc608424fdc2a10c7527e618b880093eb392418b8e4a93db03f40aa49b78e8217a24ccc5a7088924b63718256915f21ac599886e909b220410844c3958612ac26184a690571a2412e87db8622387a3a9c6411dc610942ae877f0c7f18fc2264725895612bc566454793321c9229fc9b70fb50cfe4db846d067e213449644e199ee26644574329936e138212ece0f133233dc41583290ea6097429f85471cc9099e70789b704cd1fd64db87f48e4f26dc39349e9936e0cfa3f7c9b70fdd1cc670789b70e610cae70789b7065527964db884c909726dc425463b9c1e18ea30cc99919ee1862330ce0f0cc111e670784788a67383c4cc8cf7105614ca150c99919ee0a82313c99919ee189a30bc99919ee185a15dc9990575186e4cc8cf70c3520ee4cc8cf7107515ce4cc8cf70ae50bce4cc82f282472664091449599ee12522eeccf713321772325ccf70c95002e67b800b1a06346a343ce0f19ee26644158686884b26dc212444d936e11324f1ce0f1c2d278667b8d0093bf33dc67f49dd9c1e3862377c90d0ddd1f8e3f186c9166621aa247cab30f3613e424785a293b324842a988649257027449544c5958612ac26284a683fb12cc4eb413182620dbc10881fd0b85)))) (q (q (ReplayFast.packedGroup 6 0x352427680ed15820e6c2678cbb108e09844f08d150ed23bbc0568009097a292c52c83cf09463c7415c83e1080e102420280d913b60f4452489f303ea1c1407b85471a6a23b44ef8d11136a35544ba819b08ea2a3c6f2856b1cc2076c23a8de507a21de406c8d49099e11c41f28173034e07243be80370e01076e55c8d1f034e0c5c0b9877d0f0e00dc0418700833732ec42382610c92278468a864d1a9225cc1e887790a8e23b44ef8d11136a35544ba82f518721dc440484ed0736133c7778ab5199a15942b78e610992347c6938c4d1a7a1f4c6a88625054e18d441685450152376c6f285291bda15ac32f89dd145500260568ab71a0e2aec48d896310123524560839b099e32ec423826113c234543b48eef0012347c4ed89f30982066c23a8af91bca15ac73081db15722adc3cf84b502e605d40b285b1092e27b40fa84b90f0e07a404181d283b7213c4ef89b11aaa25d40f08ec709720f4418b8f1d0936123412f895712aa20e45248549143a1ab407e8835105e209c0ed8511117622bc0fd880a8337258c55d891b157e0e6c3b48ab71a0e20244ed89f30982279c4f780091a3e2ae40568d4909da03b42678cbb108e09844f08d151dde2ad466688050f3e12d42b28c390a8e09942d8849704be39842b789df0ee23b1c78e89b11aaa25d40cd8557098e06a448481cb115e1edc3e589250bfe182c28581e489932ad43b489db099e07540e482fd0a320d9c3a787b7104e072c4118a1c88e332ec42382610c92278468a864d1a9225cc42789df1a2226d46aa897505ea197c55a878b199e15dc3b78c390a8e294430f8d3d1aa20a9c4168df11c0e2774330851313c6380c6f68ddb0a8a18d4626861687a316c45a285c6862f036465d884704c219244f08d150c9a25cc17a865f109e277c667878b0ef230e42a38a51131a3544153882d1be2381c4ee86610a26278c7018ded1bb61514626883a83c3276c4a5894d132a287441388ae833732ec42382610c92278468a864d12e60bd4124845f06ce1f1c4a38c4d128a180c6e8898d0f22354415380a903c207ac23889f8801302b455b8d0715762afc48d89631012352427680ed15820e6c26787691dde15dc3cd876f0a8e2a442d889db081a07d43b8877b13e6176c41c8e610982125c78e8ec7001211d457c84b91bca03642b583e51552138c12583e1115e0f444b888790a3d00267638abb0ed220e44ed89e713e6341c47689df1a221e6c560891b157e0e6c2678ab719762ad4666856f03aa002412483670f8e0bf40e481cd0876128c3c084c910020ed454383170335002641185571212131c0e5872f0e461cb43db87cb001217fc0f2451f81fa15e2271ccbb108e098432489e11a2a19344b9854711da277c68889b51aaa25d417a865f158212e476381f5187213246268a8f09c2187c69e8d51054e20b46f88e0713ba198428989e31c0637b46ec8dd10b3a0d4402184e3056a04b43be43e59976211c130864913c2345432689730a8e23b44ef8d11136a35544ba82f50cbe036461c8d1d11063544153882d1be2381c4ee86610a26278c7018ded1bb6151431a8a4f0c4907962c385c483ab2ad43b488391e3a0e6c4ed89f3098232ec42382610c92278468a864d12e626d46aa897505ea15dc2678eef1a3a220c6a882a7105a07543b4882283ab24240e580a90f6e22bc0d989250bfe182c1bc85c907dd02a612483670f8e251c4a283130152374424a86591bb21894294863513ba151433085130ab62982074ce0513c502b655f84ed12c62b0455d891b0736133c55b8101042e040c562869d0bb2205455c8087156a2aa457c8701025a1aec0568f1d1496126c246880103aa07441e7809504d61aa455040ad957e040c0808815156a11d42308ab715761764355869d010e2b1455c891b12c6202427680ed15820e6c2678769015a12f45298a59079e0f941f084070812101407482fd07de0d8c3d187210d821aa43fb81df0f0d02b655f891b15760e6c4b184ed156e1a740818101102a2ad435d8e1f08ea39846a48ac51572213c4ef8cbb108e09844f08d071a2a347c69588131aaa25d42b58de50bb216044048e350ed23bbc40081e5015a06f42e583790c1e184443441e595722b042f4851f03ca04a228fc475010e2b042678ab70b5e17a40fa8aa1079e122c28f875503a91c0640c8208815b03f465d884704c219244f08d150c9a25cc17a865f08f2213c4ef8d111a4e3acc56081f50e0202b42a38d351ba2294469e87910c4a35446f88635054e381c2a28dd913ba156c31c8aaf1c5a18ec4f18aa48d7711840438ac1099e12cc1e783e1080e102435d896b061e07c43c34aa187c2101c56986ba92c71da44048a708af32adc2f488010a4215e438f451f86f222bc4b1824b05aa0bf4400851911fe147c43440e9956a22bc4b1824b096e0bf407480b90a320d8c54788690d82156423e491b95762acc55b8ab10ef2173c2e3476f8b9e1e6c53a406f814e075c286806f154116ae13187b28a4f13dc2d8420795862adc49e839b1582114c52585ab12921dd445c85930ef2209448d892b0b5e06f414682030cca11ec3b78527040e2a0a571c5cf0ac92b7e561825e903b1c8440e4add9bda37641538d51125e2b6e5558d3c95b30d44145447188e2092422f8a8c94bb0a9c312882d0c6a37c42a28e071bb6) (q (ReplayFast.packedGroup 6 0x3b1c25c840d0aca1aac2e3865101b21e8c667884f0ef2347c4ef8c390a8e26c45288d550c4a26344ba8d5105ea0a9c32f882d1be2381c4ee8661005a140c0ea4181957e02a448d806f1a920e6c4b18ac1155211d4730856b1bca11cc57c846100120934404842b1d66133c65d884704c227846838d15156e38d432487691dde3c74262847f093e387c0d381810012258c56084cf08fe387c05484751bca15ac65d884704c219244f08d071a2a19346a489730ba223b44ef8d11136a35544ba82f50cbe11e44a58abb0736129c25e8f1d1cc220247598ab71c6a1da477781db129a2b420edca5103b61e8c3cb879b1a3e18944c68d51054e20b46f88e0713ba38b4720866b11622654457887910e621dc0cf86350a8a376c6f68e0313c638a434b8e3d117a21f44f48ebb1156394c2808a1b0ad1076e4a689090819060676384b90302127c0d384a702e605940db820b07f21acc1ca824b006e1edc36d851903e2175c1a487248303213c4ef8d1103b6092c12288af0d6621e4439887b006e04b40cf8ac91ba2099c7248e4b0f1227d433986a30d8201240c041db958211fc70f8cbb108e098432489e11a2a19344b9884f13be34444da8d5512ea0bd432f847909723b1c25384c51e3a10ac7598e35096e2a3c2e881b714a204b430f86b30b3a37443c88df115ba1cc20eac22d03d507264108772836f0eb41da815382aa2b840a9406f95762ae43cd806f10721032037cab715762afc48d8009101202a423a81b715721e6c2b58de508e611844b1839b1a0e3bbc03780a908ea258c2678abb12360e6c78e88090ed22ae455b8ac50aee39842b58de51582341c77789db100a07844f98ec7097213046a483e480df073465d884704c219244f08d150c9a34746958ab90aee35043298d111106355c4ba82f51582133c23f8e1f093e129c2628f1d1cc209342158eb31c6a3b1c25c8d49039228dc724878913ea37443518acd0b3a114c1a8804300de07c42eb814d076a0bba0e6c84f13bd06de55c879b0ed2060e4ca8991125a22ba056c0450e2902a655f891b12c62b040048eb315760e6c65d884704c227846838d15156e19243b48ab5015a16442c9826513be3444054818312aa255c40a4183956a1e7c404842b099e38d47778f1d08fe127c70f81a7034a35247308ad51bca060c2b581b30aae0de476384c70f961d3c08a824b06760fe417e826f127206dc6e881cc81532adc55d8abf1236258c00480ad167616242c88ab50f3e20243b480a913b62a4c516883904be26cc38386a90aa209442a48703106a011441788270422178c3a5874f010e0d3c30088ff090d02a665d884704c219244f08d071a2a193455b8abb157e246c4b18009015a164c13289df1a2226d432988831aae25d417a8ab9199a151c2b78b3b0b222ad43cf880915820e6c2678e350ed23bbc78e847f1c3e075456084cf08fe387c1cd8f1d157215dc68e8ab50f3e09347598e350ed23bbc12483670f8e02a44a38e4b128a0c4c6e884950f22189431482a71bb2398419589ce83ab37942b581b30aae238c26387cb022a092c1fc89391a9207220e6cd3304cd02b655a839b0ed202b441c8564815b073455a879f10122b042678ab7094e11fc24f84bd1002069c0d28ad503062ad42ab84c7035202b20e6cab50f3e20242678ab715722b140e689db1526097c41c855104a220d4417882712de1d3c1a041cd95722ad43cf880915822adc253847f097a200405488e3104602b20e4ce611976211c130864913c234543268ab90aee34746958d410ca63acc5608d5512ea0bd432f84790cc622c44f2887d117a395c7208e2d13ba381c6f8882d054e354444185d11a22066e47689de815b276c377824b039607ec14c895b0a2e2572054cab9156a09241b387c705fa110447f8087037e0844001854b11f500b673086350a8a376c6f68e0313c638bc720866b0d2e22c445e867d10fa3b4c7738541084e10943bf844d0b0a14ac7718ecf1d7622ac3ed863b189a0a82004c96315822aec48d8abf0736133c65d884704c227846838d15156e1da47778d491012002403e85910b12164c59d854711da277c68889b51aaa25d44ed83d113e627bc4f387710e06130469a802d08ea37940f0856b1d8e12e473080a91236258c55d8abf07361da455b8d071012276c4f984c1001201f42c885890b260f443818d35005a2b04267847503c212e406c8e611d8e15ac6f28af908c207d459d8d4909da03b4777879b152a103441c8f1d07ca2aa427183e1048a0f3c2458073041200dc096874b0692287a054cd1f01522ae45548af903ea133c0b9817502ca1e1c3be855f010600dc0d3870081530c5c78e848d04be255c4aa8a2d10720f3c2a98a1d081a0f8420588270f4621a428c891d060a0964567402d87361da440489db13e613041e8877103ea32ec42382610c92278468a864d1a9225cc2a388ed13be34444da8d5512ea0bd427680ed099e3bbc55a8ccd0f3e12d42b2856f1522125c12f8e611d8e3c740548ab50f3e1da40568547197633342b788ed13be34443b489db13de3b1c0ea839b13e6130456084cf04920d9c26482fd094607342558781080e0ed45438a8b005902b62ab8823015a1f2a054cd1f1a4e34f46a882a7105a02a42ab84c70f9606a4056c1cb1211002655b8d0715762afc48d89631012) (ReplayFast.packedGroup 6 0x276c4f789e71566282c3cd82ef07a224840f08e610ee23b1c18488010b221f043c58a731a2234b420f8a790f2237c4703842314c237b46ec8a291a7a187c528817302ca0c9c0db8233849612da088c3bf15820dfc1e7840b15762adc066880900121da44ed89ef13ce2acc505879b0b5a0bbc1e88921081a1dc418481110ec622bc2fe854d12261f840d4871f0e7a29ac56785250b75044629083ef14a629ac11940ed956e132455940cd88ea2ad4066895512ae15e455940cd8526374455f8d491976211c1308475199a335c0048abb077e2adc33a8c39133615bc2d58d17022226c453c87911572134468f800b0c9a10945588ab508be13b4560837f0aea3bbc0768d071a22349c5598a0b0aca176c0538e61092e3b1c44380cd09163134301892f0c4a28a46ec8df30a52195c30884230d32269c0f5836506920a7c2ef40cd9cc2029c65d884708ea333466b8c39133615bc2d58ac11a0e34446938f1d09a22ac455a845f161e3524276837f1d6603b41e783c9080e06940d380d907a21d9c0fa85bf041200dc6268603125e28a46ec8529090e033402e888501b613a2243c34903d61b82088cabb08ea2ad42a5811110722aca088cabb08ea2ad43b4880913b6279c1df8ac10526374455f8d491976211c1308ccd19ae002455b86751872266c2b785ab1a2e341c6888d2d083e29e43c887990b621dec3b881f515622a542bb800b0c9a1094587837f0aea3bbc5598a0b096a273c7308ec70dde12f4242848b09660bbc184880100fa1c0c62686030c3e34f45148dd91be614a432b861108461a644d386251a3a0d9c03981110f92208c1064111890e0d8429285df14d608cc3b381110a291bbe7308f1d15820dfc4f984c11a9232ec423826108ea333466b8c39133615bc2d58d171a2234b420f8a790f222ac455a8b0f09da3acc07683cf12660f7c20380f70792036462686030c3e34f45148dd90a521b84066876d11090bbe53e85b2819b2ac406580cd006e014417746e19976211c1308cd7133615bc2d58d171a2234b420f8a790f22002c32684251be6195c308842b069e0d2470f87210b9a199c458867d0c7a0bc4158863f0a823b9c769887d117a395c7218e290d32269c30b86bb99c2067467146998ab615ac530467588ea2ad42a28ab2877f1da44048a7085272aec00482930ed227ac40489da85272adc560845306fe2afc276876901da0a4c55b877907a22aca149cab100860d4440489db106e20c44f789e710520a4c3b183bf10520a4c3b18837156e2acc50589210f3616b4457854d07a2103448987e10ee217f40d4871f0e7a29f453588c10f090efe55c84d11566282c2ab88af03c22ad412584950a3a12dc0eb83d103ea13dc3a5805d110a2b5c06d83be85272ac41a880431582114c23a8263156a0a2c1498ab30aca029c2ef467394fa1b82329ca6519c1108e560842b1d66174432986670845198677386559db6217c76e44f999c213e4671465388563c7431e82f1056218fc2a08ee71da621f445e8e571c8638a4267843b1c3d192623687f51da610ac7738685107d18d6009800f10b100d601a8ab285eb194c17a462992e60bd230cc6530ca910964b9865485e3109417842c3884a0b0a308c9dd0cc117464ee8e2e8b9b2774716429b85362782130c26113c117266ab89748b5733b44ef4585895e287a098c1311579160e3288aba8b03194455d457994262aea2afcad5157d0a0614089ec862f0c5c55f454b84a22aea2a3c5ab157d15165718aba8883110455e451f94ea2aea28bc919157d144e2e68ab48a17239c5594503861e13641b3808304920c1a280c0ff0d31138e1be812f088e1efa264c76f157512561c68aa8849b13b4126438187021ee2146c0fd051912363ed849088e321f43fa40a981521512038cabf0f6609d4038444d869e160a1e5cab5156624842ab898b036605841bc43ad87962b021cac9d9141d0cae33a82a6800b318462f800501b101c61388070862f0d3c38d4313914a172a177c76711910a9e55c85ad10c108d611a85be854307d42e34299834a069c1374267825a04ac10442659076151212ccd49145109463cc840c845b34f44e1420795b626320fdc619054d07a625e83ce83cb1fac50041db8cfa1caa0eac4950c3d02a6683883a80df21f475d8ed31d9e3b9c77185410e89002655d8009158624f4054824b00de2524763895712aa3c6c5598475101215ac6f28cbb108e098432489e11a0e34543268ab70ed23bbc4578e6110f221cc0cf8181158a347c6958d410a8e194c47689df1a22349c69e8d5712ea0bd432f8d49102a35445288a5c8303202450e882708ed02a655d8009158624f403784751bca246c5598ac3156e25241cd8ac114961dd425c84b7081203642b5878b1d8e255c4aa8f1b1976211c130864913c2341c68a864d1dde39846a488150ca225cc667884f1a3e277c4d88c4d0ba235545288975131a0bd46a8865f054e20b46f88e0713ba198428989e31c0637b46ec8ddb1ba215141038c39107501be0048ab3156a2b0c4ab8955102900260048ab2805b265c4c885668013258c560842b1d662aec48d8abf0736133c65d884704c219244f08d071a2a193455b8e350ed23bbc0048809049a02a423084750f1611cc6f2856b00de35244b9818113b627cc4f789e712aa252441c89570982))) (q (q (ReplayFast.packedGroup 6 0x11962e9851e88b72ad42ab85070b0511361a48720887b0e6c24f43bf91a2236c46b88d9077e21ba21ac48d12ed10c61a888dc877f2ae429085ef077d10b647f85088843137472943f1945205566888882816f2ae455a80b7157628bc0aa8ab0874f20241d340b7957202dc3e18ab683ff3acc56086671c8607fa1efcac106fe12cc23f83df079d07f6560837f03f907fe45881fe877f1b8439843a99a3a0efc55c40b7801202dc561895512ae2ad440a8ab285e3168422e42d79566313430142b185e20ac20aac155157507fe47889e482ab202406682d70f6607fc004876902aa2aca16bc1ff00121da414f8ab302ab2ad455c8799156e0c9c0aa88df0b4907fe23480b682632adc2878ab10b2624340ff877905ae0dcc09883f0861b2ae42d6879b115e14842f143038cfa38a44258e4310fd0b5e3a28ab685030de43a540f3834a03ca0cec5930ef224aa0b4cab51566155c3848507121102de0b480b7156105a6066809b15820e142238ab7157e0a3c232845b156a11ac1268433086a202419d874f0a320d8c43980ed1566155c55d8ab3156a2adc3cf8513028206742c8816905010a3e25e8a4b13ad026e2458469091610b404d41fb8b4e166a0f6c9210901065e4e18aab03f506463bd83ee82db010c56c4155956a1e7c490855703dd03e61bc87e28137122c1868ab7019a122c0c88abf15761b4c55a81550b22113455985570f3e05b40cb8ab30b222afc55d846508b6119c235880d0862108413b82790dce1ccc359807f05be12b416a80f90a320cd41b1816102d22b342e782810136200a07ccab30b222afc2ca80a703ae058440f8921124a03f407c83030a221dec12582cb10d5065e19d833d0a32029c0b0415582aa03342458191156e2afc55d8ab50f32119c369846b0ee610c4210827704f21b9c35981970b221d0c0b6851101fa207c16b4197957e09dc13c8ab5032e155c559419795761d5445a86b30eaa13545598519156a1e644908ac50a02141c2f987cb12122874125850d008a251c0cb4155819a122c0c88abb08ce11ac21e8ab502aa155c5594155901a2aec233846b09522afc13b84210862203455d846708ca116c55a846b0a3207b42ca8ab3014e075c3cf892102aa092c3e541ed8a322acc4908abf0dce09dc13c86b315761b4c28081ed156a1e7c053840c83db2ad43cf880d08ce2afc23585d7117e243c03e80730d3606cc1d487cb044607b414744a990d20de455981b2887b0cec4048ab515661e7c2ab851903dd0c3605b8ab085af075c309869a832f137c0a841918eb62ae424580cd156e296c55d84330ee505561a78733099e0bf41828947151a10f4043830d05aa0c2c16b81f10b3e1b6425480c700d600f40aa8197041d05b652d8591089a2004559816d0322155c2cf8597014e13323b9c46b08ce1d5455a8799067614645598557116a057c0b080a70e691cc62d287308a1f1644474415f8a1e057c4004755956a1e64406833b0a322acc2ab87550b4e17642cd4755956a155c3aa476f814e1c223adc48b016e2ac23aac75b0a0d1b261bc86c90a9a0dea3a8c82d1be11d2e2a7886a8e8b164c3bc81bc8e6707cc4ac46e1957219b43a086e086470c8c55a473186f21cdc2a7876284ab2ad43cc855104a91cbe59f845c8e5b3c7419f471f8e3e17d2395c5930ef216ba391c61f040d0c8e191820c8a1b07d42864377834a0dda389c1a706ed0c8e2aa879904a90b0e16183228a1b2aec3cc850c8e0f13544c04701917a0f8a377c9fd04211b8622e8b3f0e0d19d64418a288c6331843188c5e8b7f376c20f44a1964a12822ddc59102d217a2163c779058d152e091856e8a4b37c428ace070b99107e6f88e070c22198c20f448b8ed22024538448780860d44064448598c21b6462f445f899e127a211ca6101d2222c31c819f134d107e6f685cd14c2390454043e391560cfa1dfcab71a0e15dc51f40cd885e0332198ceb10d150c266e8869885df164439942938ba2288a076c81d158103360048abb156e03340768ab31416091e404876912aa255c12f8111030220ca0f0ce431cad03b6066856b1bca0a4c6e88d491976211c130800b077e2b040768d071a2a1934212865f1a3e202455b837f157600242ba87691dde091c24584b31c3e11e4177878b1566282c49081e11cc23b1c4cd861d14e626c46888a791a4e1e446f88e07084629846f68dd9145234f44978d331a6a1d4452887590e250bbe4048769001204445594247877e2b041bf80cd10121da44ed89f3098215ac6f282931ba22afc6a48cbb108e098400580ed1572341c68a864d084a197c78e84d11a3e2adc2158eb3157600242ba8eef079e0f241f18407057206940d38ab307a224843bc8e61156230e406c899b0c3a04443c58a73136229e43c88df11c0e18441778779156207d40b9817502ca1e7c2ab87870efa2a4401b8209048e0cc43ec81d300be018c40142ef999e29444c68a291bb237b453085d10cce22c433e863d05e20ac431f85411dce3b4c43e88bd1cae390c715863b0c7231341324111956a1e7c19385570fca131c0d4857881db2aec076895512ae194455940ed877e2b0408884b31c3e03342b58de5052637446a48cbb108e09840058d071a2a1934212865f08f2122c24284bd01da266c30e8ab1156e15dc55d880906fe00242ba87691dde) (ReplayFast.packedGroup 6 0x1e6c0918f1d07be022c25381830c3a387c25e8ec714e611e409881fd1a22121461c888309c226240ac406d816e11d440480891576144c2e98009146227cc1cd84cf094e03ac6f28e35018a3bbc05b856b06de24d41e081271cc22afc55c84cf156e15dc68e8cbb108e09846838d151a563504005864f094e03ac2398f1d0f160a2413f82870d6a0b9c1a28ab3189a029c1b1879b0246352428f85cb0c3a29e455881f514e60bd40eb8d110cbe04ac036888302ae28a40b28185135a25844168a5103fd049e22b8459035a2ae41cd8ab70aee347465d884704c2341c68a8d2b1a82002c3278dd10c323ac449a8ec71282078c7308abf094e12f478e8eef0f162acc6268909024618745398d1105de374455c839b156e15dc68e8cbb108e09846838d151a5635043c58c4d024618745398d11110617243c8894103c62acc484879b1bca15ac005864f0c32197c75889351d8e1f5425384bd093e11cc78e8e35042e0524363828f024e07d46a481ab08d628a4095806d1db63b746ec83e101ca106420f8a8f066a2ac2093c1491d6212f42d7895f1dba049a177c1bb0a9235242358edd0fe6257c177436f9576174c04480091cc2144c5188eef016e1e2c65d8ac108a6374455c8ab70aee347442382611a0e34546958d410016193c30c8ac108563acc2b58f1d1bca1da45598c4d0f36048c30e8a731a22060c7638d49146d0cd641e8156851f00d41d341ff9c3e0ea42df412795722adc2bb8d1d108e09846838d151a563504005864f1ba218642b58de50ed2313409381231d8e18745398d111a9228da0d7cdf10249049e55c8ab30f36049a044cab701122aec5588a9d15722ac4559879b0a3d049671a8480811302dc23a808881db173c28f408990120222045c37f098902263b48abb0a26174c0928a311e3a02dc0768ab3126a1e2c65d8c4d024618745398ab91a3a211c1308d171a561784005864d0f36133c7308abf1bca3bbc3ea89eb0ad60e6c0f18941093e2adc68389091a22220c2e482f50cbe0c3471a836f15720c4c0fa8ab70f1632ec62681230c3a29cc6838d111106352451484cf051e37446ec8ab91a3a211c1308d171a5617842e4882d014a028c005864d05ea197c24f8f1d1c6a107c41e81ff03ae06ac12286b5035e0cd40458817128e02221b7c36f1ba21e441f9856b1bca1e2c65d861d14e62ae468e884704c2345c69585e10016193455b8d071a22220c2e482f50cbe37443c88df11c0e18442e58d49145237646f68a610ba239043358697117a0cbc19f88ab091a119c1d48a5102e60dca1f9cdd10ad620f420f8dd91a9228a21b9c1650ef90dbe55f804306a20cf423285cb03ea07fc1b7430d91ae2364186428f8146010c0ff826f0d6a075a0ffc12b00da053a0a5c04306a2032a076c0b708ea37943c58cbb189a048c30e8a731572347442382611a2e34ac2f08513156e341c68888830b9203b46e887911be2398455d85d3024a2b041bf8a310986118423989d7095e12142598e1f0016193417a856b0cbe3c742158eb31dde07fc2b58de50f1632ec62681230c3a29cc55c8d1d108e098468b8d2b0bc2341c68888830b9237443c88df11c0e3984559800b0c9a0bd432f847910121e6c7778769024e14cc0a58e351a92147c5148c391bb213841d484de83ff07fc6a48a2883ff3b1c70385cd1ba211e46f28eb31bb212046f68e3514c215d471481fe81db2aec55980b7157e2ae42898ac106fe049451889d708e611841a88ac106fe1e6c55b845f0b3a0a3c1a88043158212bc1bf80a70b9e0dd419e836301da16140f8812b06dd0a3e14785cb0a3e075c0fa833d06df206c243428f808604ac4df81f50b9505667308d1d1a0e18944e18dd91bda29842e88667116219f44258ee71da621f445e8e571c8638ac147863a8297176c24b412795661b0c55c814b02b211142058379124a247459987e30b3e18cc093871513de279c39f8acf14d2178a147c5290c7107f655989210b5a1e6c55b87790b260fcc28585e706e504960928ab1016e174c23a80091566248455c85ad0ed22aec3cd8c4d0ad63794289809b156e15dc68e8cbb108e09846838d151a563504005864f0f16049461c899b0c3a29cc68888830b920bd432f8abf06de07f470f84791e3a2b0412688091cc20dfc2ba847308c23bbc261828f090a143c2708625138620b46f88e070b9a102c0ff8e2914c237b46ed8d490751102e22286c886df174c05b8475156e00243b48abb033b2ae453b880915661e6c2d68921054620e438887c50e6d04962e980b708ea202455c851301362adc3b48abb15820dfc004890d033a1de42c987410e861484491876308160dbc29c8125153a17e22f7c34906c6267a0cec19d156d174e23480b68a6723643f5830c8a5335241d4451395862adc55c851308d202da289c7c30012225455c8ac31566160c4ab45118036006400e87868a13381c308441f9142227470f8e4b083d14064d38577156d12a6299882a8527376c2948ded0c2212a414944df9ba21a6423385d1091a3904455866b0d2e3aec45888bd10fa27a2266cac306fe133c1e4448b956e189c24544a98ad62982066c42f019a1f0c004448b8aee269a240cdd10ad637647038611146911ae6f28d1d15723744556424184e20902233cde50ad6280a05bcab9016e1da4559845b03c5)) (q (ReplayFast.packedGroup 6 0x2ad423487f089ff14cc42242c186d20b0226bc0fb030a054a08ec12f0f7d046e08e811b0c622aca25dc51905560faa123c24715750a6e14d8ce104c2211c65d8aff19c5121e26d8a82850b2ac402282848223044455d446f8f3610320cbc197156d081e2b9820688d715cc23543a9820e0ea219ac335157d0a06083828086271c7c55b41e5814e0c4a078c0f103c90a4e23a829288bf03ac55d414b82962ac2098c13115650fb62f78abe858f0b1c55d435f86be1cca1eac48715610f2e3898ac286ef0ddc56143a58a1e2af21c2c45f158509461288aba869b28bc55d434795721cbc2f8427584ea1ce2062c0c515750cb64498a0a864b007400c8622803f008c00f862285432aec3bc80c4850720a46e841d184d61e6c0e842198ed2282426c83a483ff07d43bc878e829f136425c414989b6148a02fc1491575015e4ab880900ae284402f889911360834559892115761e7c48483d511aa0f2a02fcabb00be015c444879f1565043634d851680bf226c4488abd00ae017a034c0d50a69017e12f8555157e2aec29e805f10722aca02fc2a1127a0e6c7778ac1088e087c12f821313a22ac41a7812f0a6e1b7c28880450192017403b8219041d015e1f68ab9157e224455e889b11323bbc55a805704e611bc55d812f0736274412f8957127a084c560811311a6111c02f8ab1069e2acc41c86ad0542253c03486df008a0ad40a7806b0219017e12f8eef104a14b4356805e82ff0e141414069841a203c484853680af2aec1f688911136015a02fc5590775015e55c8ab5022605fc0c4818700ae1ab4559883880af015c55c8eef156a04bc1dd855908d2044c55f8abd127a2b041be84bb1396252412f852d15620d3c27f83eb04960fd40ff84d70e4213a419286be80af24f455c8eef156a04bc1dd855910122afc02b8a090fd613fc4324057957a2ad40c48eef1582111c0c2837d12fa2ae40c384d906fa11a455e83fd00b6015c172834709e6138c19682c080af017c02b81d280b701a402d81d2868f0d341a3872089ff2484559422984520f3a0bfceef156a04bc089846902fe1ab4559883887ab2acc2a885db09fd0b4e16782d307a903564428a8901aa13a229ac9530d1e13a21f6c8990a69086656083ed06fa09dc10c45359566160c4ab4505957a0d3c03b82e084730de440485050e1d086610c82388a672cbc420452d902214d20f2ca0903c903b60768aba8a532aec3bc80c48a4b2dcc4ed451f95fa05e2289c8c30411142e721866b116219f431e82b10c7e150426fcee71da621f445e84c58622395a177c2ef156d130647788f3159d1206268887483fb3b1c2368ed303f911c627a8abe847b08f4107406f9c6a1a5c45e8ec71d6621f47698ac10d0a10ac037446b840e28a2232c67d00dd116672a88aa857b0af4560445780ee200a1c9c18503121a8c11f839286b72aec3b887930b950d661ad8ac281af2ac403d835901ae031a222cab106ba0172217cd11136234b42f0441f83ea171a175c22b05d5102e2758a1c87e70d9c1f2c249128d0e4e51284b6840f266c3218cd714e6344c2ee8207156d0e461c9839103ad0f7e122839113910f3677383c18a821fb2151cab90f360a8a1dfc07d00ee20020d7cde5105a06ba1d6c87911890ea608c853913a5065e30b8196874f347c13243739ba2119a1abc3570fbd023e36d808f00710c361868abe86df1594559432988a21e920fecec71d7a3b3c1948ee903f90cc6763864885873b1c75e8ecf1dd21904161863f0aba07641988ee486b713441e4423d89d208f41ff42ad9572044c156409181220f3219ac35103ae2372195c4790cc50c360eb82e685df162429642b98cb61c7a149c4d904922542147c8cb15850a260898862850f035c06e820e84ff2334561425b83ae177a0ffc11307f507f63f6855d03b33b1c21587ac82730d6c50740fd827203f20d6c7770b6106ae3c58a72811b133c046419d8dda3b6a0c1c0dd00cd05967158eb1091a38f44558e59117a0b6423841599572134408981d082af2ae426881d882931ddc2e341379a2215b451441318f36096a093c4cf0c69042608484090f0101be71a848d0d2e22ac37c806e81fb04dc10440eb8eee0312066cd071a221c8c55b40c58b8e2d142d840b78e562ada04dcd3d0b9101b640480b708ea01b455c8ab715621324559406d80da10bc04d876913e6276a04dc76900da10bc066876915762adc04d80c51c6a0c3455940c580da1da42178a7115722adc2bb8d1d1976211c1308d071a2a34ac6a080c500da352453c80b70f16266c30e8a731a22220c514882d1bca15ac005864f05ea197c73087691576026c2178a311e3a3bbc267839b098203ac1d48a51077e1e645178ab303063b1c25c83e481d710ac7598df11c0e184455b8ddb052637b415c8a6112e20eb41ea85d11c3e03f425e8e411c5219ac34b8e3d116222f443e87ef1d7622ac7298e4b0de6227c4db40cd958229c2062cab901362b0c44a8ab312ae160a04dc06d1572033455b406d901201b2044cab914fe0caa036c0b708ea1da455d806d01122adc1868ab281171e4429240899bca0224289809b1582114c2b58dd11a3a32ec423826100162ae455b85770c9e341c68a8d2b1a82186432f87691576174c267806d0856114475980b708e60e6c2ba80c51dde1e2c5598c4d033a) (ReplayFast.packedGroup 6 0x3d407844bb8ed212ea2b7c1070add05860b085be8d370734667829b0d36266c5284687907222a22d8cccf053607343438d490c5229e42d8869a8337066c22f8ab2833732ec42382611a92266c0cd86871a2e18a453c8d07085d1afe32686be855318a468382a88d8729e431446bf855218a22ccc59915691ad609186428d37345c68989b4823b0e3c08e468d8226240a2f4cab91a3a15dc2f44571939a0c9437f85708d0f002c68b864c8cdb1e6c076465b8702075a32cc1f50189195e55b82a087472ad43cf83a2874f185c1d346499bca37b4429463980860ad2014c0d5156a2ae40fc811300520164274460b8dce01fa1d3c501074d10c62188abe88e311c43da46098c16182443243878cfe2392191cab5142a0c8a09ac135070d000600086b08c6b24a43de40cd999e0a6c00581cd1a2e19344cd8a511a2626d453c82f50cbe18447038df1105a033451445e79c6a1242226c44d158513f626784fc84cb269c13289310bcd12967108abd0cfe129222bcab103ae115a1cecab90f361b0a00bcac309ea129a009c017001e004c561839d06d50bbe17781ba81d3298407488a30c71090e1218926875b24341d6462186ae24343f48ab08bf72034139837906f617ec42d86c9156517ee406827306f22824437443f84da13d421f458b821610241fc456f823e202a28fc76908d229c2260cac3112209fa0bbc51f02ed11361c785f087ff045412043cd90fa0f321d7c5570c41056e0b9815b199e338423342d7956a33342c58466855310bc53c4241948e2ad2118cabf06ae1c6a10dc559055e0faa0e3c6b1057d05be5608eb3085605bc346875282d721743124155944a0ffa071c4c11c9103861a7830c817b195c32c88a31be102ee3d08ab28157261431a4023956e3134091819b00461fe45288ab3197602ec62681230336008c55d8a5101562acc3cf840c81772ae409b893113420b1c002844c8157038462681231976066c0118a5107362aec3fc864918720b5c2b78ccd09c2317c55980a70bb2176c55f8275015606ec5608155017602f4071824082ab2afc13883670bbd038e453821b01b21a8c07d86db0d4a05ac1d78d490462055451440e1989a048c65d819b004629441cd8abb0ff2192461c82d70ade33342708ab304a22afc4048a110aae318462f80e101c6046c3cf85d90bf6176c2ff81bb07d62234560887306f2148412687cf0cda1cf422e81c709b6092c4c789b9096e11cc154464995661e7c076463b9a0e10ba31ac51904b105560dc81548c67266c2b746219242188230fc27704f202aa2f9c8090e6d12a61d783b902a5073e26d81ce826f347c6838d49026d096655f869b067502ae2548258813f027c055830489531ac40aa446799ae29ca0fdcab3121207ec106444d9872138220fcabf04de0d4418643a19a9229e2011c0cd1a9228a2010c0210046007456084b30a450666352814d033227121cacabb04a2250450885d915350d563b484690be5088e1aa844c822f155c4928a1707d503f608b83a101e707c406d8952811f032c02e808e816b02d40538ab3156a159205acabb014e2adc05a87770b8d02d662681230c86098400580a3014a0f7c6838d150c9a2aec55b837d06d6075c111814f08d21eac06c858f1bca272412580fd1a9232ec0cd878b01e6111c07b842f1a22054c05a8a7903121a8c61c82f510921384066861f145220b46f88657072a029c4e0841e872b37446ec897b0c220e5468f8a94872b27346a48c4d09c218944d38abb1e3637945598aed08563b1c6e8856b1012119c34c8e2b0ba2390c3338e570f1a39844aa88bd102a0cbc667867d0d0e394c45581fd095238d444889cb07290dae56184f50d620daa309cabb0f36172a093c475024d17a66958d40831f3b6c76e885f12be063c2f446039bca15ac54b45e199c2338c37b86fd159d166650885e088272acc2098599010e0742231c463158517e61b58ac28a7b153429e41cf822a073c15341b595721e6c2d681b48be32b0c268849e832f341c0cb45b394f61e8c50385b28bdf24f456144c18982392a2f3c9a1000915c64d08571033d178645b8ab48bbb088412043b38d6a0ecc1054235843608d211bc21b046d0bbe55b877705dd174e45e88ab06630cbc19845bf83661bba119c86d06f608ca09fc161082604fc108413d82f204f40bb45b98126269a211cded14c2108c6fd45b59a0e187c2d8c99b14a1024e4e680928b2f392452f8e4a879b3b4c34083cc8b0b14644cf413195662484098421994222ad4122821888c7133c23140938aee067c55c80031342083a01cc093007115ce36186e304ae1f8a0d6cabb0f3606b20e9cabb14320312031cac309e2129a02cc05900c6074a2b6cab30aae24843d385ad0b2d00a655a8473022600a20aacab71a0e0552185c23f06160bfa2b3c9650ec9027655b809d0596295c4fb87d68aab169439b4229843e08a22a8c9ff141a1cfa19ec0a7157e0cf41a789168a7b21e41bd438784120e1c2dc45398c26082229bc8790ec104360868abe8a672b0c259837f06b114b6268837f110d137e7148e430cd622c433e84df1095108e5308423110237e2252c3111ca5128656184a10949148e560837f04532b0410784e9045102ce08a81130acd02be05780b305c1145e4868a5513ee1e0c2da43a3956a155c50a83a28a1f))))) (q (q (q (ReplayFast.packedGroup 6 0x75c16083ed03151d2e093855e85e31d0c17841fd999e374424583091c5238f472988ab03fa1a243228d0705a11d2608d87f28b572afc2d583848dc330e4558854b05e6333c37080048e8b296c26e8a430d8e1eec03e81fe8a7301d4351401f803e0012132cc390c662ac452282648933075c29c4399957e0e5c1cc830c858b11a40a3c38f058905163198a4c81af110c097846902f612643518145028e035a30dc0050c351cfe2fe8c608e2724fc09c465d8cba24f2162c12f05891b5613c86b68cbb0e141cd441181520dca079cab10f9a03cc2084421917a21f419f81db11561e54210430d82b20c322d5c39902b22a122c6c559022a1b540be43d983aa0f52074c0e91c510ace66b87308517347c2d5427389be269a0bfc27309ea05fa048c6f7030501065608abd0966114c115834b05d20184131809105661c4c020828a83cf079c1ec409d8ef20b2c04e851b0b1a19741bc473d94c2174239ccd07085d1ae613486b88b93347c69384df0b91018611584b300c10d7655e835d00ee17922b8c9790ae20f52399cdd902ad04e62a981388b5729342d546ed949a075235fc7791566031234cc32d092d1a364d38ddb0c9119fe26c868c8cdf044c23a81768acf159c27f45dd8716177204ec779013918ae267837f094d055e37b81568133291404c45c18cfa170226fcd0714890e3655e8e2109bd0af61c682bc8c3b2b0c267838f094d0ba655e822b09660ba22f2cabd045612cc17045d59162390c2ad410b88120dfc08584d107f10f6e4f983da8b9b1e7c34a8cbb009d048e35a812319ae32ec667879f0d29113e27a844e8b8321fc1e045ab9a4e0f521e6cec70dfa070472083110cce395c45888bd07990cc6115828a85f3191472c8e5305f21be4198455b9d662b0416b867f1156396475d8aa289a7352455a878b039a29342da83d4887f111c26b441386fe12e21fdc62b01be2ac21f2c1890096019a1e8c5e91a1210ba1c3cdd90dd90cce3c686590f0d0c6605382e68603376c2ad42d7870e1292164c3f7164a0fea0b0c4e1148a229c32940bb9566155c0b080ba858b112c21f422d9c6a1232102c4cf07c9080628480e70c21078e02782d7197507762a58a448307156c34c85cd1c52056a0b8cccd0d7d056e763850b0381055e28a85cd01cf228c6f640cf89c2269a04cc22d0bed025626a830080e719fc72c88e50631013e30e8a730b561754319404784d20a64406835104de075c10b80750a4a134455d807302262acc1cd80991242011c55d8ab3156e013c3bb83d0809f203414c826304da09bc13481d700ea149455d815900e613c42768e611566026455b819b042e3bbc6f283510306013c2b5865f012a035427b83d0812b15ac6838cbb108e0984229804308560e6c0898d4909a2379425b856104961da40ad817302e2147c23b89d9115e10bc6888eb3134a097c14182c914f216d470f8f1d130e039c23c8515018607044d081dc809f060c6838cbb108e09841cd852509a201cc089870b101a0a64131826d04de09a40eb80751576056427884ed1a9239845598099156e066c10b8eef1bca07ac02784ed09e20d4406a84f707a1013e25b856104961da40ad81730a3e11dc457842f1a220a0c53c85b50dde261c4bc8eb308a6010c215839b1bca12dc4d2824b1c3e2764457847904be0a0c78e84a31bb21c946f681f10b9a1a940e080fb0589011e5608941127e06ec28f8581121228742a980a10ac21034023841304d607442f28157009e02543a480ce83bb19bc530418388a601cc26b880d0532098c137826903ae01d429284d102262acc1cd80e70cb21e1a073c0a1080e1da423b84b7049620a445740c38d46060c107409984de09a40eb852515760564199807315660d4404286010532044c268808503a20e6c55b84ed09e2085c20688390bb6128c0dd80e715821c2c29380c3159a1b0404c81dc8383387c55e8ec70a7d01ce0ac833304da2aec137829904d2075c131880d156a284453889db158214145598ab51422085c3cf8565048206cc08889c51072176c0d4870704021334299820d010a01cc12584bd03c60704300807d0f6e170456b8925040a134a0bbc17715690f5668383d5156d1b8e125886c87ab25e437185771a3e29120acc4d105321ccc5598ab7157609a40eb826f0532196439c826b0f3e1e6c55a81590542013c1ea47399576103441c4733893e0e6a292c525158224d2292c26f0532252429283331355149613682631412203429288290e66092c3f587068e6722bc5594505957a08ac25985048e631e2c539472f8f16291212dc25b157d1cae26788068e471b4c4d8471f8c662912389c9a501221d5a387cd270135015602a8aa68e13048c53985ab0baa152a35fc6b519ae16ac16b8cbb0a95192e32586be85531894369864d05511b0e31286d30c9a17a436146ff8c4a1b4c32689b10d8503f607e8ab08b9b38242e645d19c121742308ce090c211bf670385d0817b20b405e46f7905a37ca377c79101791bb63c88df28b9334fc2e446e39a7e28a214dc29b1a291b7e14d8d1680170a6c005426184c23452369c2611a2d1896130800a89c31384312464389c2344a30ec99b0c39182e4cd86428247048c30e4207962e182a0cbc207032d115e00a8456838f071c56140e181c22afa140c1050501086e3b4821a81e3) (q (ReplayFast.packedGroup 6 0x388461c860b0c4a1e2c5598557199e335c53986d30c9a00646e885e90c3219741d086ef08f22ae43cd85771a3a15ac2a68abf157a39847638ab1062e1cd46f289870a2a3134061812f08d2187c6838dd91a9207546f68a4514c2269c71483731c861314252866b117a22ac197846d1da61a1449e8f1d0fa23ac475d8ecf1dd21fb42ae80bf1dc5030e0928abd1c422acc2ab80191ba231342b5878b1872182c6678cd714e61b4c2f483a115620c5c6f289870a2a189432686190dde11e47308eef127a3c7468387d11d62182c2ab8ccf19ae29cc6888de5157215dc68e8dd11c422af46a481d50cea29146ec89a708460dcc7148e43098a129433588bd05b20f8a05fc7cd0fe606242c682f080e73bbc49e872c80332ac40928abd0cba1b543c58c390c162acc2ab8ccf19ae29cc36981251a0e10bc1d08d491666153403985591572347462681d5148a2a543c5860b199e335c5398abf1a0e344433a8ab90aee269c6ed8e211562066c05e84790f360b147778abd035e010c1a78e611d8e0c5c39a88090bae37941348751127a3c742b5827b0a2a006455c879b157a06bc1a7837f05d21414259847f098602fc133862f0996073c0c5817d0ed206d200cceb10c920e3476d8edd0f9a1fcc20d84190032062417880c3022a03cc23980ef02f107562a582bb197631843bb85fd0c2506be22a835e824b01cc5598713128103ae23c87330cce22c418140739cc22afc763878b0cba30e430586251562156471a84cf1566155c6678cd714e61b4c326841f1ba215ac0398abd1c420c4462680eb034e06941608d490abe341c777893d084a3794688842f1e3a11fc32f83a11d6211e44c386630a2a22c47208e57117a0cfc43e88ab03b6179c76d8edd0f2a298420d80051bda0aec6ec81d50ae2008a075cab100e62af462683111c42107c2b58dd11872182c312878b1566155c6678cd714e61b4c326854d099e38d47308ec70cba2ae468e85e90aee0e8430c86ef08f2198c49e8f1d08fe3ac44588d071a2203ac77787b51bca261c28a8e411cae22f443e8ed30d0a352433a8dd91bda29842f388ab05863aec3448ecf0c8a3ba41b987ed134e15745228ee30e920aea075ce35157a0c44710860b0c4a1e2c6678cd714e61b4c3268dd10bd218641d086ef08f2198c73088b1157215dc68e8ab1157e0d3c62680eb0eee079438d8de51a921c02075cabd062238846e88e351d8e30e45588cbb004637643998e411cae22f419f887d1156076c2f38edb1dba1e54184841b0c3501ce20f856b1ba2182c312878b1566155c6678cd714e61b4c32685530a9a2afc71a8e611d8e197455885590a8e01cc0d381a5058235242af8d071dde10946f2842f0cbe0e844c3850901d6107c2b58c390c1618943c58ab30aae333c66b8a730da619346e8865d00e6352421281a51562069c2af8de50cbe341c21783a1130e14242ac8abf058224f477781130a8e296c2a9854d1c6a39842bb81c302ee0e6c0dd846108e6275417785891976008c3638dd909ba37b43318a610ba239044a188bd065e0cfc4558e53045a38f41b98e29134e387c25884ad090a313430b40eb9a3e03ac75882ef1976008c3198dd9024a29146f68edb1dba1e5421189bd09ba17440cf86631c82269c458894306e622f411683e281d724f440489eb06fe18ac1db84770ac101ce32e8ab3083e151c2b58dd10c1618943c58557199e335c53986d30c9a154c2a68e351cc23b1c5588ab91a3a17a43cd83a10c321bbc49e80730f6a37944c38509035e04bc075815c835f3ac41778cbb004637646f68a610ba239043358943116222f443e8ed30d0a06bc1b081fd1c3e228456281ba83fb31343cd85771cc230e454a87451a92103439f81fc835f2ae440485570aa61534467874d050a14842a183711572296c0dd89410b12169c363829080e7197455f84cf1566107c55c893d0c1618943c58557199e335c53986d30c9a37442f4861907421bbc3cd85771a3a151c2a9854d1c6a398477781af1dde2acc20f893d0a8e155c66784cf1c6a1e2c1bf87d1082618ac1db8e1f096e09242b58dd10c16335c53986d30bd20e846f289870a2a189432686190dde11e4720866b1a0e39846268d491bca30e43058cd714e6344455c85771a3a374455886751bb237b43a98e29128638f403988bd06e60cbc19f89a7115629147298597057506be75882ef0046376437b82010842387c1cd8ab1069e2ae452d8ec7094e0b6c16a806d0f8e06bc3f987cd0af60bc40c4803d03ea04542c680550aa910867588dd11cc2341c1778cbb004618cc6ec8733148a390433588b108420c246a489a685230a4422e45558ed6099a2a3cf1d1279107e3c5860b1566155c6678cd714e6154c2a68abf1c6a398432e8ab103360b142a38eef1a92313420f8ab30aa6155220fcab91a3e1c8c0d381a50daa0e8420f8d07157a387c2ce8eb1127a3c741778cbb0046099405e8ddb08f2055c3248e41128619ac16c84208dab2afc1a886d48e032af41888e210c16335c5398d111c6a19d46ec87331bda39043a98e570bce1c023a9ca611bf221ec6fd44219d8e38a44a18e3d084115563cd840d0bb206ea0dac1b50aa91b560d381a505320e643ae841e85831b541ef86b082bb2afc30e8469071e133c12684e3088e130c1db83c704ee218c0a9810f02ba) (ReplayFast.packedGroup 6 0x264a48ab308be2acc00487790189002665d88470c4a1e2c01d88090ad63744559800906220a146f28eef1c6a30e402786d30c9a24f4759807b114e020c18789690c02092c13d8c4d0a321edc68f89b11cc2190c1798ccf032e18642e480bd0ea237642848ded0cc6298445885d11c823524208806e80f70a1401d8809127a2b0403d842b1d662acc5588659001232ec027878b0ad637441888ec71bca3bbc71a80491a9202140b98ccf0d3603344ab89550c6629e433185810516261c68f8dd91bda341c53085d11cc2313472088b101ae1192042c809156224f45608ab30cb20a1403d8049025604b40048abf069e1364089839b0ed60ff435e82b480f7053c1cd405b87560ef2024c1af0f0d00ee559845f1566002414284d902262afc01d82a1009100ee14282a1007501261a58ab10086196403d805d018e029c54a86ad00b100ee558865900922bf449e8ac10b3a27040eb803a80932ac432c804300b60294024812b045a24f4560405b9562010c49e8ac101a61b6a01dc6a315fa1364089803b03b501260a88914808b1e6c0fd403b89b21a8c0b1814f06160e0c042803b0d9900260048ab308bd00260048ac11279002655980090ef20312004cabd15660a1455882d50092021c04280830012225444b86590736255c49e8839029e13ac20586a3008a1b6c133821913b6279c02d4049957a012444a8a311e36398465d8847009e1b4c16a89b11a3e3134559842b0f16387c1428ec71bca3bbc4ab893d1d66341c6a488150dfe29e4667863304ca134c6ed8649017a1d4408682010a7d002614284d902260e6c34e814f0d46255c4aa840b008a196436d826704321dac10583db00120ee4352405b957a22545188f1b1cc232ec423804f0da626c470f8e351a921aac0628815081a1bfc53c877b199e1e8c319856909a607f2024c2d515622af45598abf14960a1426c811301520e6c0a78957127a20e402483690206084c09680a5006e097c34e814302020d8c1b484d902261c2c0a7824d03aa0bb402d86db0cb1040613f810103f21b6c17f86a3030e092c02e822309760fa2081cab305aa0a141cd814f1c6a040c683842b0f1632ec73082ba82072acc024851905aa20e44aa895707360a1426c81130152040c55e8ab3050a12541cd8a4b0152085c34e81430412086440488690392276a081c4eb0d961ab415686b103021daa024cab305aa0a1455e8a4b0206084c024825e82072acc16a828509b2044c1cd870b029e2afc71a81f708561e2c65d8d071cc20aea080c1f50d5217b40de85af0f46080c146848708f6199202dc6a3030e062c390872503cd01265588037025a180455e839b029e136408981010206176434e8143102a07e40fa85ed0712127402d820f0726012423e41f98db61a8c190880083ef2ac424a84d905fa09140eb8601049a2af452588170d620ab40fb81f9063e0b0216acab304f50b0e0c586e485832ac41df84828577211c02786d31362352453c86ff1a3e387c55e8de51dde3c6c34f88b912aa3acc40a8ccf0c66291414580bd0ea207f423c810d1c92392c0e088ff01261a32148c37f09cd0a1655c8ab3107211ba13dc95712aa19420fecac108563acc6f28eef017a1d4408684790e4d007e6938643003e29320c2cddb1bda214a054c0a90d7d05f61d3837281532524559845f01522b0449e413794c20f32054cc390c1632ec02786d30f162afc5588ab31dde38d40fe8abd1c420c440c2867f1bca155c6678633149a26d432c817d025a04ac09b8d4918c229e41168dd1127a15ac4c38eb3019a198c28a895712aa39042c08e571a3e0a2c62682d90c4e02a46ec842306e609ea0becabd069e1e341cd814f02fa1e1a13dce6100dd09ce0348560845b2ac41a7859d0c7106165598ab912ae25542c140d395621674021835304cd025e2888abd069e1ffc172818501f6135c33c812908fa034c2288473012d07f6559855303fa225c12f41fd9566154c41c840d0c1e1a7412f41db847e101c1fb41d582261c2c25c89110b1612dc2398009095206240c386a30ff625a20e7c59d15620d4402184531382075c04741c38d4213a20d7c4d713e60e6c23b87aa833f34d42b78d32820b0414083884c82fb135c3d5876907b505e655f83410146096209bc5fd0c0a1032092c019158624f2086c56b0a2903ce225826d0c8e0e443df40ef84e6376a06bc26506e5006600c8934817f1b4c31d83a080e7269c3e784e08033398455f878b0cba182c3128ab10ab2049455e8e21156615342ab8ccf19ae29cc369864d003237442b580bf160606940898d491a0e109421783a10dde11e407786e903ae31341218de5130e145454a8d1f127a11fc4ea8eb1096212b40798dd91bda298403984690dce028406b811c81df049471080191ba230e430586250f162acc2ab8ccf19ae29cc369864d0cba02fc6a484251a0e10bc1d086ef08f206940d38b030ad615345588abd1cc20c5c0868de5127a261c23f85151d6203bc32e80bf1566155c08988090ab2070c28f817681df347c626807314c237b40778dd881e7352461c860b19ae29cc55880ef826e0a2c4d08931000a0aea039c93d1e3a3bbc7108abd1d8e30e45588e29071a390c2628edb1dba1e5433588bd05b2106c4de800500e6067c15d88ab148a1294061c9a706e502fe55c8a95024a))) (q (ReplayFast.packedGroup 6 0x12341ca83731532140207ecd1f189a39842b58de51ba2211c312804f0da61934212865f0a1220247778e35079a174c759848d13d60dcc13280db999e10da039c03301b624d45048abd00e624342c987790012387c404856b1a92379478e8eef156619b41d485450b62398432f847901f2341c7598e350ad6387c6e88de51976211c0e686d3136229e44c385151c8219a44588ccf1a3e1e2c6888d2712f237646f68a611c52156c1b989a7189a077207ccd331a6a067c3ac80f881b738d470f8de5006615ac6a48dd11976211c312800900aa341c130864d084a197c23c8ac3156601cc2a281cd0e7229e44c385151c8219a4667866d1a3e10ac26a8413157a24343c58f1d1dde31342a58e61148a134c6ec84231c52070434b8e3d1d66174c3ea812111ca21cc067c5b906e5030e0dc812880e700cc03989351d66387c6f2856b1a92374465d88470c4a013c369864d084a197c23c8abd0f1601540048f1d1c6a2acc0818ccf0c6629344da8a79130e145472086691a0e134c06180731566253408340c39bb2347c6f68a611c521a5c71e82d91cc224d47598eef117a21f43f780c31d76067c4d08a6680e700245618055157e2ac45598e351c3e3794019856b1a92374465d88470c4a30e402786d30c9a109432f84790e7229e44c385151c8219a468384d506fe044c3858413157a1e2c78e8eef1cc2033c73080091586015455f8ab309aa0dfc089870b082600cc3c58c4d1c6a387c6f2856b1a92374465d88470c4a30e402786d30c9a109432f847915861ce453c89870a2a39043348d0706fe10ac5588abd1e3a3bbc0318dd91bda29847148697038238f42e98eb31ca623941ca8e491c960dcc6678072819f347c62680631bb237b45308e290d2e38f42e98e5311ca3924725837311fe1f3c04980ce80e723fc3e783a680c732ec61c804f1a222b0c558824d09aa0f6401182f31356128c6308c5f09e212ac36c403380662acc3bc80c4806700245618abf006628242298055092a2ac41a8852500c608ac404816d10f62acc457824b00e60dec28c825b07161ae2039c5590aa61adc24b8217049e147410440639012018c68f8abf001200cc02a8c4d1566398470f8d491976211c02786d31a0e10bc53c819b0f16379478e8eef1c6a25340818ccf0c6609942698ddb030a1d4405e8085040238a47208e3d0cd21a5c45e832f00e603f418d8e53126a036a07ece29199e2ac46838043001230e450484530f1632ec6f28f1d1dde267449a856b0ab627ec6998d35033e024c3ac837902321f8a06dc8ab1d6611b475d87ee80e70024561812d12962424206826b022616741b6406380662acc4a6810680672acc0198779018900ce55f859d00122b0c02a84d506fe044c385841308a612545588351049a011c0eb8073096608ac21d80630c2a069c35880fd04ce00cc56382ea80e700245618055092a2afc2ce8ab1008e09341a88cbb108e313438486d31a92341c3258d110e7229e455984d506fe044c385842b1d8e379478e8eef1c6a2af470f8e61061a096c278836303d601cc55f80091586015424a8ab1008e16741a8825b06c60c3427881d700862acc26a837f02261c2c20984530f36196429381cf0d4a017409680fb041e1ac406d811e80e7347c6938979017a021423c8e410cd201cc45e832f0cfa0f047738ed310fa3acc08081f50189047e3928358821b0de44d18210818724d47598ac11a923bbc71a81030fde333c75d863311562914061848c815b14443c4831b1092290c35184d710f21b6c4f980ac80ab2acc02a8ab9129a041e4a58582820725344a5857881bb392472588ff09ae21543be884900060c4a06bc777020e047c15c4055957201540d68ab280ab015455c866d156501ce61c8ab11c6a395c34b8e491c960c6c47f80730309026e76d8edd033a19544dd87430b2216842c3862d0b89015665d8847009e1b4c2f48d1d157215dc312864f00122b0c2678de51e3a3bbc71a80551ba215ac30c865f01362b04759837f0856035c21d8023017e1d446ec85091bda298473083cc81af379468e8ab90aee32ec42386250c9e013c36985e900aa374430c856b0cbe387c23c809b158210ac75980091e3a3bbc6a48a79130e145473081c114c237b46ec80c78cea341c688409b9572250449f85811565015655f8ab915622a540048ac3099e0d440218055157e00243c58cbb1e3a031c1888d071566313432c8101108e013c36985e9157215dc68e8d111a4e026c0cd8de51dde35241ca86751cc202f43a880d680ab2b0420984530b3a2acc3cd86590a4e01740e786a504ce03ec02a820f12fe133406e803f01b613c41da83c50e4a0654036835c818f066c55f8cbb187200243c58f1d1566313432c8101108e013c36985e9157215dc68e8eef1a920e5453c8e61199e031a080cab100860d4456184cf0826114c2ce81cf0d4a099c1e380550999035e7588c39199e18cc6f28e35148a269c6ed81851bda08042e886631c8205942b583cd13f63b6c76e88a70236217a069cde50ad627ea063ceb11c3e2af40278633149a349c7638de51c6a25e405e808508f239045368669030a22c42458c6118be229c1fd80a98c6e24dc52185c0810b37943a8810c80f709d42ee84950d621262037c367047608dc4c1400992920024142867f158224f201dc0a70685) (q (ReplayFast.packedGroup 6 0x152c04e8a451156269c75d83731daa05bc322825d020e1a2206ecec709723b4c77387ed0aba076475d88ab1ca61e2405686a315c20372084c10f0801041e18d80d8820703f400487b5009503f60048ac309ea2afa060c5590aae0eea054c6751a0e344204ac79b0d51014e2e681cc809b13d455f404b95622acc32b403390e61f7443540098012074c559400980122b0c02984d500662acc55f83670096163c09384750492044c3e383f3072e1c1c05489830592099c558804d01721a8c2a2817a80df38d407e404b809600cc0048ac3157e014c26a83f28097012c49a8ac080972acc02585d90bb6125a025c0c115661594206826b006600245618abf00a601bc04a801b041e012c337406f892a09d426a823b00de09c405440c195662ac43bc80c481530d9c13a8982812b014c019800915860dfc274829280df0d9c26a823b00de0e2c4c1405380a62b045598ab9013611bc2ec81ba80a7002456180a9099e00cc124847515722acc3cd837f0522240c0848693022a2afc1b387c7012a0bf4512808708ba1d1c0298189080613c43368ab101aa00f41f280c1159a07c42888167000d014e1c280530cda1d2c55840fd8d2e036c72040e79c6a19a43318e410622387c39940df85e61cba06dc6fd01ce1742054cab91566026c23785d9092d027672988e51c92392c18d8a0311fe1f3c245409b81ea03fc2c04095958613b4257862a806700cc0e98ab280e72b0c36a85aa806700cc5598779018901563c58cbb00e500ce0198ac1126a32ec42386251872013c369864d00663ac4560878b1a9237940048f1d1dde38d47638ab3013a29e417a80db062201546e8856b10121bbc4c385090cc6341c0808ccf0c66134c6ec8ded14c217447208e5705b2026c0198ac100aa20240808ccf0012036c683856b19761e2c559809d108e189402786d30c9a352453c82f51ba21bbc6f289870a123c747778e61062238d43318ec7189a025204dce21092238a437c8e3d10fa037c76983730d0a0f047738edb1dba1e544de8631189a0e9a04acc39009e18cc5268eb1116215ac6e88ab11bca38d41ec8dd91bda29842e88e4102ca02a40be405581b60c4465d878b00662b040048ab3013a211c312804f0da619346a48a7905ea3ac478e8eef1a0e3134730810300662b0440480550202333a02acde519761e2c0198ac100120154559809d108e189402786d30c9a352453c82f51e3a31342b5865f1cc2341c6888eef0c660f643a88509012a03f46f68ddb04ca347c2378ac10bb2176c0dd409581b60c4471a80091e3a37943c58033156631342b58cbb158230e404e88470c4a013c369864d1a9229e417a865f1a0e344431983d90ea214243318e611d623bbc1d38ddb030a37b42e883cd1c823b6c76e8165137a106404980d31a3e00cc5598ac1012a17642ed81ba812b00245618055157e2ac4559879b00662b0406d804306b6184c354877b0136020c187844512d2025405286e9048a0cdc0e3409b94b6026c32a89250b4216440c785a28207040c6678a11101229c2081ce211872013c6888ec71bca38d431983d9017a021423c8e410cc6395c45888bd0ba621f42488ed3030a1a141d383c1114e046c3304101942229c207eceb1158238d4453811b0caa105c09b40df810a390417c40db80662b046a480db01be333c508880914e1037e65d804f0f1618cc5268d0707b1036e626803315822af470f8cbb0f1630e40048ab1156602744238625009e1b4c3268d4914f20bd47638eb11bca3c747778e35017a021423c8e410cd2398453688b1030a20244f580a91a0e036c1d340a99d62318462f88a701be02a204ec847009e1b4c4d889b5072a333c0a24073851631342a5403381fa01cc18880330ad6374465d88471a92379471a809d156619b42a281cd0b621b4c4d8865f14f2261c28486631ba2379465d8847039a1b4c4d88a79130e333c68f89351d660c443c580091e3a3bbc71a8d07189a152c1458a451bb2108c6f685d11c82395c16c810109221be443e87ef1d7639844554101926a3acc50487791012002478e8eef1c6a164c4868e61075222f407c887d134e1fbc1b98434813b03f43bc8009158601cc18880330ad6374465d88471a9201546f28f1d1dde38d4559842b0a66173c2a280230b96341c0e685b11bb21e8c130842f0cbe37b453c8a61130e17442848e410cc6395c73088090ad638d41e685d31d66124452d87d513d6145c04e84fe81fb00cc07e8cbb108e013c3698073062215ac6e8878b1a9201546f280091c6a2acc0818ccf0c6629344da8a79130e341c2698dd91bda29842e88e411cae0c4471a8de50ad6033433189351d660b646678ac31e3a3bbc2998021189a030c1b9848d0df221f43f78ebb1cc222aa061cc3915621e2c65d83a704ca03640618d1e81fb01cc0048f1d15860154019856b1bca374429980231bb237b453083111c6a352465d88470c4a013c369864d084a197c39c8a79130e142433185d11c821a5c5598d0708561e2c07e80091e3a2b0c039805509aa00cc2b58de51ba214cc0118dd91bda29841888e351a9232ec42386251872013c369864d084a197c39c8a79130e142433185d11c821a5c5598d070856104c55881b9025203646268e610ad637946a48dd1108e189402786d30c9a109432f85091dde38d41e685d31d66) (ReplayFast.packedGroup 6 0x1e6c206883880a31894369864d15822af42598abf1cc212840288023017e374417a86ef00b1034e3bb80c5156502c64048ac1157a12cc2298505045602d43068acb10f61ca200cc9350031024e3bb80c480eb0d441cc82e705320afa00cc007003217bc03a8ab3065a024c4f5880908ee06ec1cd89110426176c206826b015f0bec12286b10559024e003832d013606ea03ac019000e2ae4559832d0f3616b449081bb0bb6154c2cd406588f2199a02fc1f10295016e22b820880332afc032801900b601d42f7405b95662ae449f89410b01006655985290242347c0328c4d0d6a006449e8abd023a341c1308de5156635240538f1d1cc23884763878b1dde30e42b28ccf19ae29cc325842f1a2229e402d8eb100be32ec2a5826507b2376c04280bd0ea219241008e291c861314285866b0ba63b6c76e8795094a26f420c86310126034a02dc11d022617bc2688abf00ca029c5b7839b157a0d3c24a84b31012075c4708221015e0b8405884770ac2016c1d886a48243019455980a70f36103208ec0651566029c55c879b081901f63c58ddb09be269a032c39b00ca163c03e4107854a0a742ef407d928224fc55c8ab3121211ba039c0690f01019600c893d1e3a250449f8b6f1cc2388455e878b1dde37940908ab91a3e35246838ab31212159466780e7053601946e888090ad6017c212865f1976073423c89b11a2229e40458c4d0a960f645228dd90c0638a472184c50cd6174c2528373134e09946998d35033e1de43ac8107047101960908ab91a0e2acc4a0893f12121594667829b1a92347c3c58c4d0d6a335c53989b114f201942948e210f162afc00c893d157a341c2f78941127e24242b28ccf0d6a335c5398d111a92017c65d854b07b202140cd8de50ad6197c23c8eb11e3a3984777807309da13c408e4065957e0e6c55e85ef069e12544b6896709661794229835d05d208ac03e86151596019427b85ae8243250449f8ab3121211ba03ac6e90b1d01be268847504ea1254296806f06fe03cc11e849b00e9047e2298330823b38843c58d07023a09946998d35139a376c32487591c5219540ad411d9872388455e82651bb619247148e43098a056c33585d31db63b7425284190092034a087ccbb009d038e3b8877b01c5006655f801909ea17ba00cc0190bdd042629b873680330e3c00c84710bdd00660848ab3000e1fac5048119003217ba084c5ef02122acc2c7810f08d2244412580070232272a079c27501e5046649083ea821f1afc0924109957e042427a85ee82132acc08485d90bb606ea084c00715662ae409884c90249041e1bc85eb0acd006635f80188093012420780d881fb180c71440f794d61692079c6a704860822075cec71ba22b042158ab90aee347478e8eb3149a19d46ec86031c52390c72b88bd10fa3b4c77387ed0aba076475d88ab05ae0dcc4d38d071489036e1318992816b0af4560405184d22af4229822b06962b0c259837f135e1794030805104de099c07b81c307ad02b655c8d1d0aee1c3a050cac315820dfc6e8805900460e12037cac307021ac429940598ad637944c385091d8e2b042158eb31e3a376430180db071a15d407587d11c3d012e3cd8572800f001c22f8ab28093036420a8484802f044c23484d901420a241ef80b509c609e40244007800e005c49e400980b21a3a003ce611d6638d465d88470012012c03780fd07be2b0455f8d0704c2352426c837d051202d455980530c9619fc6f2856b0cbe044c3858867049610144048007157e0d3c2ca83ed0b0a0da43db810709de07cc19440079c3e11e42178a79025e12e4081800701e6022c72086691162138c13c8dd11a2211a43d580d908561e2c76380491e360a8432c8c39015a395c45e86fb1156394c71e8e290c0637641ec8c4d05e501261be812f02261ac403f81350a7206da003cabf101202d41f684f309b20df414484ef01aa1014089870b097204bc360818b159a07c400381df0091041e09786c10316143a081cabd025e10fc1a7833281fb005c4a440e780161934683829a81cb211c0278722811737446f2856b01150376107823f02a901be00b8ab915661e6c037409d866a043c129406f881a20e200bc0171566074a00bcac30012005c2348147157d005e55f8ac3001203f40378ab3013a2b04089838f099e11a402580130bf2005c1e586e7023a202422484430f6a096428c836906c624d409788670512092c07287b70585027600484e3157e2b0c37389aa80df01bc5608ab9156602742ec85db037502763cd840c80df2b0c004812f01fa040c4048ab9071e133c234804b0fa2111c2718abd156619b455f861d00de057400c83c7076e0e745048153031a16dc1bc85fb0e9a21ac310824b021101be6e88ac301fa0024097810308c6008c6ec8cbb108e2ae42bb804f017e1bdc301806f1a92189468e864f084a37942b5865f0fa2387c23c80e7157a398445e832f1c6a38a471e838f099e111c21588091e3a012c759887d0d0203746e88ac301fa002409781031566118c0118dd91976211c55c85770cda30e402780bf0dee180c0378d490c4a347432784251bca15ac32f87d11c3e11e40738abd1cc222f4197842b1d6621f43408e351c5238f4683804b087e1e2c78e8c4d013a333c55c809b0aca176424b409d9d6615ac6f28dd11c6a)))) (q (q (ReplayFast.packedGroup 6 0x39453c82f50cbe016412380d30ac224443b5840505ee0cec01281d70bae0d243604025822605dc01280ae80b33984560897f00460162029cabf06a21674186404988be2aca021ccbb009d00ae0038ab300562ae43cd808912962424206403b8ef627bc459402b95662ae43cd8a91099e2afc01d8dd100322b04215837f049a1e2c0038ab3157216b43cd85771a3a3984759802b09ea13c40d6805309923bbc6a4860b04f632ec36986c31e3a17a453c86ef018e376437b8201009211d413a812704a60a4408a80b301aa0bc41a388df0e82010c70f8183134e20241bc8051199e18cc6838a44809300ec2b58ab9157e00ac3058d49156606b402986c31ba21b4c2f48a790dde37944c38509000e09ec78e8cbb09ea3bbc27884cf00322b04209842b06fe09343c5879b0aee398475980a91bb2180c37e815b1c560dcc4d38c4d1a0e20244908ab90992347452280210c661b8408d8049199e089c1bc855704650146508898a80870d3c1c0805a8057133c01d801915820dfc0038ab3157216b43cd8009101200ac129831704620454059834711b2231c0a485bd0e060312015c4cf1ba22b04215837f1d8e1e2c55c879b0aee347400385751cc23acc6f2802b124215ac65d88470c4a193c021892115721e6c19682a304be29dc2ed85530b4a14c41e140438fa2341c70f82610bd21864027865f017e11e404586671162352433e80eb0c66333c508832711be0182015c80912421ddc01589f1094e035c25e857b06f214ec38b8715120e242c2f986c50aa217d201dc019158210ac1bf8ec7157e09343c58ab315721e6c2bb8d1d000e00241968e611d66066c0218453058a3bbc26784130b3a02746f2804b00a213c40d680530992026c6a4860b19761b4c12f8d070bd23c746888a790cea02f4626805f1582114c1a8837f049a12cc11589a5016a0354016845702960d8c137803b0129017e70f808508f214fc0c289a70042036407d86590331014655f8ab900322b042ce804b0f36001c0768abf06ea0da417b8363005a12da025c0191582028c0f281d704ce07d43bb89c0805b035402f872080571ddc343402181be291461c854b069a333a004c019157e00245608abd00f62acc55c800700421e6c2d6802c8043002455f801915822af45598275069e0dfc1c0802109a2125435884fb01e6196c037807703fe0312010cab3157a002455c84c9000e16b43cd801915820dfc55f824d069e2a5432c831709e2008453b8493016601ca010c019157e2af45598ac1001200ac55c800709922a5432c8e2119763524087837f00823744010817f09663c7462688470d861b4c2f48a790dde11e461c8d1d157211d4560842b1dde1e2c55f834f1cc23acc083807d199e152c52686751bb21bdc0c1848b01b20204094402b8eee0312004c6bf00322b0400380090fd628244048e21157a2afc61c860b156607b44578ccf10e6335c0d586d3005632ec3c580b1004218cc5268dd10f9e26d46a48a790116352400388091412012c2b58de50c1618940f68ccf19ae06ac369864d15822afc0158cbb0c661e2c52689b50c32197c23c87eb115e21dc490853d01f216cc2598e611d66014427a8eef129a25244a58f1d09a616046838dd9018a347c30180e3189a38a433382d10ba901461bf89d51291012e490853d157229fc025402b941225242b189971322113c153400980122acc014c5cf0ef2171a004c07f157e2af4015805100322acc626811309a20084560837f10120d3c00381d300520c9c2b2824b014e2444085817502e6196400487868053134400c8ac1092a182c55f8d4909ea3bbc55e8021049a1e2c1bf8ec709660d3c7108ccf19ae29cc36989b114f201a432c809700520ce435781d6812f196400389210226134400c8ac106fe2af425983cf0ac20fe41108247049628c410b85a90bb2086c133857f012d00a6014853480ff006455f8abd005613d42788051156606b43cd8c4d1a923bbc0108ac1049a0dfc76384b3069e38840038a95081a19642ec807d0d3629e4034824704e501a665d8ccf0c6635242b58de5158203342158e611d663c741ac84d31a0e0214061850b1bb603f2028ce210ad637943058abf0056352455c8ab30126014c361865f08f21b4c2f48a79000e16b43cd85771a3a13d477784f100322b04126837f1d8e2af4259834f152a196420685d900fa01442498a77048e02cc03483fc80fb15b450886910dba0f6c11440618a6e06d2028ccbb199e18cc6a48ac10856388455e8e611d663c74269808500fa03f4285402b80562acc150402b80322b041bf8abd09662afc0288ab90056081c271402b8c162af400c8ac100a22ae468382611a920dfc259807f1a3e15ac6f28e211566313404981230e62008c4d886ff0742197c042847900322b041bf8abd09662afc03f8093004632ec7778d071a92044c4ea84950f1610ac763834f1c42398475980d3199e09946ed86491c52390c262866b117a0b6443e867d1da63b9c2a084270562290429581d91d7622ac25283730086114c0308159061a0adc4d28215043a08a418c83e100561ab409e40d38aca20e2028c01915822afc55e802101a601440818ab280a32af400c8ac100a20dfc25989d515661e6c04d840d0bb2097a028c60b01a632ec02786d30bd23bbc00c8abd000e2a5439a80511566) (q (ReplayFast.packedGroup 6 0x28ea063ca3904b90096683802480332acc4908018818b0c0407440c38bc2240427c40c193322ae205fc01b0e6623d402b40bb942206ca059c73d147602cc03a802c812f0c4404b40b59dc602b2059c31100c902c6683842e809704ec2cf402d916222f44d4802d0152015c02540538c16014c03140af82e21ad4159401d9dd20072056cee90ab902a6773801c80af3b9c02b40a39d7a3b3a050cddb0ded0086777802080571424015409d88f200aa04dc5090cc5025e308866680ff058403f4095885a2af201ac0351565011e17a80468127192c023409199c2338c35d81a280ab247c02a408d845e07a203fcab5199e01fa044c08d01b9020671a83110e7501fe3c5871e80fb1f9408c407b956e2acc1508ab080ef10ac758407586220782022c045156500d62e7879b006901ce71e856b14750096130802480df20240804069956a271c55940638c16078a030ce1f0115017e490810880b7001455d40598a320d0202bceef0a8101563ce867280a71e2c233404b80360ac2024ce3d020a28ea023cde50ad6197a021c68b1dc900b643e86808057390433440299c823962012c6250c99002e005864c80433c7431e401d9e3a190200dcf1d0c7d006605d8ab4802f024c55d400985e22ae2003c44707b500160048ac31292001400c8ac10cfe2acc00b80091586001c45c839b098225541968839027213ac0038a6f14c6248435580c5048e1dec30383ef0dc5005e00d8dd1002e00f40c4856b0032388455980091e362b0c73088390c161e2c6f28ac108563acc6a4845f0086159465d86d3199e03343198a4d004226d46ec8a790c06055c714815b1dde04bc223802480372acc00d87790189006e0048ac3156620e400c8ac108a6341c61c860b04c2388400b856b1bca066c32f84790036007406c803d03121e2c2158f1b1cc23acc6a4845f0086159465d842f199e18cc53c84d3010a31341d381851c52056c777812f004b1df42e340178c16189400b856b1ba238843c58007156624846f28019158210ac002800915863c6c7308eb31a92117c0218cbb0da61934212865f08f20e6c41c8565199e18cc52689b514f2022c0108dd90c0638a40ad8eef025e272c35680c107d6092c4e440219072159422f84d2802f2af400c8ac108a62afc002834f0736087c0a7878d041d00160048ac31292001c0048ab915662b0c53b85ad0f36178c0028ac300ae0a3c3828686800b001c0048ab915662b0c53b85ad0f36178c68382a30e8e0064560845f025200143c58cbb004a10ac3e18e211e3639847598021157e001c00487c3157a006456083810456098c229804b02da0a5400b40219ba23134010402580122acc00c8ac1085639847598809000e2ae43e18e2115860a8c53b879b0e2221346f2860b1a92117c08786c30cbe11e436985e914f21e2c65d8921054e15dc68e8f1b00c21b5c6678633149a19d404280ef0c0638a40ad8eef1395008655c85771a3a1ad4312864f0e121b4c21786191a2202b437784791a92008433a89a71bb2024200bc0db157d002655f80091566005c01484f5004a001c19682751012248450487eb092e176c2a9852f10e100a600b8009000e25240158019158201c455980f10d310096003832d01e2125a00bc01700560064560867f02260dfc268800700122acc19680250936091c48882fb03a2103441c402580560064560867f0ad6379455f80491a9232ec42386251566005c02186d30c9a00946e884250cbe011c0728a79130e142427a8eef092a0dfc0a784d1085639847598f1d1a0e00b4053833903ae31342b286af0766333c70f84cd0052015404580c31bb20c240e0402d805600645608abf1a0e3c7433f856b1bca01246a48cbb108e1894559801700861b4c32680251ba2109432f804701ca29e44c38509101213d4777800712420dfc0a7842b1cc23acc016824b0f6e333c02a8dd90c061bf40ad81c11c561b3c1b98029189a030a016c0471a3e2acc024802b157e005c02180191582341c6888d271e3a19fc2b58de51a9232ec42386250da619340128dd1084a197c0728a79130e142440484f51dde13c4126800712421344215837f1cc23acc31a84b70a6e035402980290cb200b2029ce1f011607043018dd912f234cc69a819f0eb217ca023c02b00322b0433f856b1bca2afc0248d491976211c3128ab3002e010c369864d004a3744212865f101213d477784f11d66001c13d866d0e7229e44c38509008e0c9c32c824b0ede2afc6838f1d1ba23524126878b0cfe044c1bf84d10e1610ac73084b701aa00b470f808b0382180c6ec8c4d00c5011e0158019158219fc2b58de5157e01246a48cbb108e1894559801700861b4c32680251ba2109432f827b0e7229e44c385091a0e344478e866d0aee13d4777837f029e10ac7308eb3199e16d44bc8dd90c061bf40ad81c11c561b3c1b98c4d018500b61a78534804b2afc00b84f100322b040158495049a0dfc2688ab3000e0d442ce804703ae177c17b8363096e00b43bc85cf0b8d005e00c8ac10056012424a80531ba232ec4238625157e341c130864d06fe005c7778d49049a19fc6f2811309a21c2c003800915660cb42b58025009232ec4238abf005600645608d0704c20dfc00b8eef1a9219fc6f28ab3000e398413d810f0e720aa41d0865f014216740258074804b) (ReplayFast.packedGroup 6 0x7e55d800500f1006625e8120801f001455a8abb0f3e2424244400180022aec007840d01e22aca007cabb000a2ad43cf8ab280032acc0028ab5001e2aec1cd801900de2b0455f801f157213c4276801100f60d3c3cf8545096a19645488001006e02ca00fc005156a003c5088abb073600640378ac109660f744f984bf10122afc27884ed002201ec1a78799007228cc54881f501662acc01e855708b6148c01981cb044a05044574019801e001455a811d00de2b02007cabf00f60d3c55d8005156a13d40078ab90f32006400f86771566155c1ce83a30afa009c28c8059124a05e41a280a7073e203401783230fce22bc140852106f215cc0d886f1029229a40c8851a805f2aec0028ab515721e6433b8ab30aae15f41ce80c10b4e012c086402795760014559825507462ad42ab83eb0fce011200fc0191576001455a800f15721e6455f84f500f60e3c40484cf1566166408a802704960fd4219833d003e0cea013cabb000a2ad40078ab90f3201ec55f84f51566166408a85570216133c404838f00320d3c3db87cb0a3201641128179068a029c099806b085210cc244850d02a600bc3d8401f8a3201a200cc00514222ad2007c005156a28440028ab5157e01ec559855715761e7c00f84f5020a040c12c85190b36021c1c7800f02261b9c07984d107d6092c28982cd05fe006200fc07b014e02d2008cabf00222ad40028ab6802301bc6a48ab7004e2ae402d810f1976211c3618005199a1b7c1e88a79156a0d3461c863304a215dc55e8abb1a3a39847598ac100f63884559801f096a17644bc8497017a3b1c215801115822adc0028ab500ee2aec0138ab9156612d412885d9092e10ac7638d49199a016c08786df07a229e465d88470d8615dc68e807b069a30e4319801f12f202f4626837f1cc23acc71080411ba20e1c3998031134e341c03f40119bca20242b584371422116c3a88011039617dc14188ae8063388455e80c5060201d404b88bd0085009e018802700ee2b0455e8abb156e0dfc5598001800a2ad43cf85650bb216640d4820d000203da018cab7000a2ad407a80ff0af22aca013cabb156e00c40fa8039157201dc55e8ac106fe009c07b4039800a223c55a403180ee2af456084b301462aec55b8005156a0dfc01380e100f6029401b82131cc2333427880571d6635241a78e21156631342b285450bb205c40578c390192034424b8d071d8e192c217842b09a2035453c8ab91a3a0f3c2bb805b0e3208ac16789791976374472480bd00fe1ccc06d8064804f2adc0028ab5004e0b1c5594027804e1964559402780ee352455e8ab7000a2ad40918d0700c610bc53c864b0062008c05e807b014a00dc560837f09660d3c064805d01a2009c55b8005156a27cc1ee40278072009c1b74031800a0f9c55a402780f600dc55e80a501a20d3c0648cbb1872084c03b8ac101462aec55b800506fe398466684f10966015c7598d491c4203ec579856b00c2023c31180d9041e0a1c3b6802715663134018841d0bb20e9c08f8497014237447638301002100e61e9814d00c200e2051c0a3158101e655a8809156600ec3cf83a300f1028e08e8abc80ef2adc55d8005156a2acc2b280f080870b64010401b814602a400d8077008602b205dc005022100ee55a80ba803b242c01d401b80360072059c0cb1561004600880b2811b03a4561404f89ca023200fc04f003d003e0078abe80b7016c03d4057849a01ea010c9a90cfa008402b801b80360ac2005cd07156e0014666800a8247341c55b8005199a0a6a00dc0110035019600880648153004405440bf802202fa05ac011016900b6008802c803b004400e402180220082090c0110c39004e0088012823b00443e8411b80220daa089c0110be1042e0088462821300442994107927a2b0a082c0110795040e0088376820300441c240fd802210f2038c01100e103e6008897e81ef004436740f380222752078c839158503be00886b281db004424f40eb8022129a072c9551585038600883c88173255c5614011956e001455a895512ae15e4559400f801e004413c80e081371e7c559406195822af417180b905a500ae2b58de51ba238d44c3809b00560c4403040c381ca030c47e85e0818703940614081956a0844375854f010209f201fc51906e90016002807a806300c401f80d081cb23dc47c84f880b7016c42b8ab4800b001455d40198fc2006205acabf09ea1cd4373844c815302a405a80e4817f3b1c215867d1a0e008406680bf056102061aa871c8053020401440e992aa2052032c06503c222c445e867d1352008402b80e580360ac2014c5f70051038e52280da81972b0406480cb05be0b7406a83ce81bf2ad426e86f5144101a655a8ab30f3e01a2067cab514220aac152871d0481017e1d2805e80fb01f40b4407380e624ec45640799566155c50a86c90ffa2812039c8ad08b23924725831b0c8a23fc067404981f6102403c814c805338d470f8073005100b670f87330092027401640499c3e1ccc2fb8e1f157a1cec014804909b9037655c865301ee178203fcccd0a9605ac08d807e803f007c3af8a26811b170c0468800803f3134384801f1565036e4d380c480170a6c00540d78dbe002a069c0530dbd02be05786de819b1bb41ea40998e7600a47248e4b0f1238f448286530132))) (q (q (ReplayFast.packedGroup 6 0x1e6455b81bf199a32ec31985771a9237444238d1d004a109468380151c3e3b1c730801100060c9423386d3016229e437783f1148a1ccc4d384dd0041001e04484e9053e01b43d785df045e027c263800700720d5c107885103ea210c024400d9a92374400b801f157600640148009199a004c03180d7084a2b0465d88470da602c453c86ef002215d455a80151c3e0dfc7638e61156e341c00e800d002e2aec00c800915822ad4508805706fe000403d84d1049201c4278802b007a2acc04d89c50482068408a84fd07f20abc14b80d500cd003655c8d1d07e21e6402a85770c661ccc00680c5134e291419286530186037427485a50b22241c46c804e8057007c55d8019002e2b0400084d100122ad4508837f002613a455983ff0f01006e0048ab5014e006a011cd07005200246668cbb1a92008c31980cd002e2b0400f8abb00320dfc26880e1095603e427880010a5a015c009807b064a188c048823d09d20d241b2829f0902177c11a81d680532adc00f89f1000a0f7455a4027916202fa010c0c50019005e00f8017156d00060008ab6803f13d403d8ab70f6a000200dc5651565005655b8005156a005405385651565005600d8ab7000a2ad455d801907360004009801100f60d3c38d84f109da01bc1ee8ac113e612cc1c08229007a007c55c8109002a134455981a5019e096a00fcabb000a2ad401c834d03ea02ca00dc4f500f62adc3da8000802f00140378ab4802b06940d38ab70ece0002009cab71566009c0008abf06ce08140028225003e009c55f8019000a333455a80d300362b0403180b10026352453c82f50f3e015c7638e61139a00043c4807b1572347c04180150a06008468384f11522387c18a831d0e32005c048843112f232ec6e880bd0e6618cc071800c804f2acc01380091569009e04680b880372afc083801b00022ada00dcab306ce08144a08225156e006a010c4cf04920d9c183401f956a16b43cd88090076166450883790ce201443f287e1121216fc1d7401b80220cb44078005156a24fc01d81bb06f224242a4870d00a1006600c8ab5000a2ada00ccab3129a252c2bc401580e2000455b4009800a2ada000cab3000a00240008abb009a2ad40788564800300146668001157a003c36f80d71a922aec55a8de507ce01bc5088809003a32ec5608eb313b6005461c8ab30aae1e7c2b2803b0b3202ec73085d90bb606a471a8497041a3b1c01981cb016210ac3188117115e1edc3e5860914f2011c16582830bfe16442e2802d189a030c2354015800a2ad42a28ab2801f0014666805280130024559400d95823acc2158064801300340048abb000a2ad44048a110002155c01d811911ae133c1cd805f097a03aa004c0051a9233340048a7901a600146838063085d002671a80130002387c6a4856b1bca003c00486290cbe0272009c005199a039a004ce611c6a003c00488091576001455a8a1100022af400e8ab300261cec45e867b048206a440a893f12962b047598ec708560082007c00d1576001455a8a110002387c04580851566155c3cf8241002a06a400784890396029c01f83ea802b008c26780fc801b001455a80b9011a2aca004c8090012001455d8ab515661e7c00685d90819003600680ff15bd003600680f515bd004e55d800503662ad43cf8001157a137406f89250a6d003655d8ab3000a2ad43cf8909081900260028ab514220e3c0028ab515762acc3cf8557001a06c455f8e61199a313405781710d6a000470f8abd1a9215ac03d8de50032005419d827904ee09b408d8dd11572347436183d10aee141c32f8a790116006c71a802b0012092c00f8009157e01ec0068019002a0cec13c827702362ae400d8005156a2aec559879f0aae06c40198001157a1f2455f807b067609b42b58de51a92313435a800502e209e413b811b0d86197c66680af07a229e40158e351c3e022c55c85771a3a374400c8e61156a2aec559879f04961f9c0e28ec70202133c30f8d07060a17dc0148441147622f410880811c7a19ec1d68cbb1872004a00fc909091232ec2a5801f1d8e04042678d070c3e0c1417e8719013217dc04388bd147619ec71e801318720254247401f9566001455d8ab50aae2ae42838909005e0c8a004cabf00f600340008abd0032005419d826d0ad637946a48c4d0d6a00140b8827904ee046c361865f199a02bc1e88a791572006c0158e351c3e022c2bb8d1d1ba22ad455d8ab30f3e155c0d88e6110d60a041bc825709ba00d400484db11d61cec61c80ed117a341c3d4861f0cf632ec2fb8a3d0025006e0028ab51566155c03e8aba802b001455a8abb15661e7c2ab81b1000214643a783eb10e604fc1bc815f038a24240c98240801b001455a8abb15661e7c2ab8001157a048425e800d142216ec0f7400d9a9200146668c4d015e05c455f800d1a0e10bc53c8093024212f41c781011d8e398455a8abb15661e7c0008e1f157a15ac03d8de50a32248419d8e3504da1b9c30f8dd1011600ac55c8d1d005217dc2bb80b7117a28ec61c867b1c7a004c34a8cba802737446268ab30002387c55e8d490ad600146668ab500f6379403f89a700e60dcc54f86450d06006c3448e491c960c6c47f87cf018d00365598005156a2aec3cf85570da201ec55f8ab90026007c28c80ab0676003400a843901dd) (ReplayFast.packedGroup 2 0xa465d8009199a003471a8ab70246000c005852d084a2acc0078633007602c401186f3005629e405e832b064a009a001cab70036007c55d8019001a133c00083670492005c0148009156a28444048ac106fe004c008807b15721e64003801f15760064006800106ce1cac04380170052002455a8a111572)) (q (ReplayFast.packedGroup 1 0x2ada000c0010171000e0728001957e2adc000807b0006001455a8ab30aca029c21840039576007c00c80171d662b046e880011cc200446a480151c3e) (ReplayFast.packedGroup 0 0x1455a8ab3000600042bc4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008080400a000000404000000000000000080008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008080400a000000404000000000000000080008400000410200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008080400a000000404000000000000000080008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 103, 170, 178, 205, 207, 218, 227, 235, 250] 0x40008080400a000000404000000000000000080008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61dc39833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124898))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xda1942682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb8569236)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d434865) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x6a054)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x20220430841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722d454839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x103175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4d82302)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235469855)) (.fork (leaf 0x10a16d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x110197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1422741081d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432845) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10d18f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xbf57723a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433829) (leaf 0x12789e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1942a845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb956b236)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x72064)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xca18c22825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2644b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5563234)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f88e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xee1bc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10e1dd)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbc5712e0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x10f1a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0xea1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ca38c62865)) (.fork (leaf 0x18628c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43b859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11218f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc54839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0xee1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xda19426845)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1141d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8d6a236)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da39452865)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346284d)) (.fork (leaf 0xee19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235464859)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19626c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0xd219c32829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11f80e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3783f) (leaf 0x115623444))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d81b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc35867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e18d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f2fc)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18624c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61cc33863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x104139) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235469895)) (.fork (leaf 0x10616d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb9d6c236)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc2d7e23c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394718c5)) (.fork (leaf 0x18622c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10914b) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11d88a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x132834))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5d64234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61d439833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b432863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1131e3)) (.fork (leaf 0x2022043c841) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c31847) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc4581300)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0xea1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de3ac738e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5d03a)) (.fork (leaf 0x16a29451825) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0x124818))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822844e891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1131a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217a1f2ca950fa22b0a1f1c39715c50f8619a8b45066d0f7e78284751e0d0f7642e8b8d10b508de7af82371ec10f3e45f83ce87b72a6457943d982d2080a1ebca150e2e2b7a1e7c8bd0405077e0ef8ad8875f0e5457143a991262254579439987322b8a1d1cd63047235921c9c885171a220a1c7c80314e626a21c5cadf0e2e1e8a1c4c4651696119a1c2c82d14290e062898ae686fb084c19d880d111501f603e861315c10d4656c817109ae09b203cc07700f229dc570434f843e1b6c369434d82e2117a1a5c36706c608421a3c1d915b10d163c4833a86871ef43e08af28683221c5c5888a867f260c4c282028677225c4488212865f170c44b886086570fac28c432987f60c962a3850e8647245c48d821280f301e43a3431f95ba151c0458226863b184c56b80ef0637047c0908210862b2b742a5808f044d0c4e2a5850e861f22cc45b820286132b5c1db830580ee039a181cad7076e01f4073430186020c0c10842fd9f023e4213bc2771b890bee13b8dc285f309dc6e042f584ee36fa177c2771b7904060808cda85db040466c42e98202335a173c10119a90b960808cd284c3098466642e184c2332a16fc26119910b5e1308cc685ab0984662426384c632ba15ec26319590aee1318caa8573098c65442b784c6329a15ac27f18910ace13f8c46856309fc62242af84fe310a156c26b184d09ce1398c16855709cc60a427584ea3022143c275180d099e5fc828704ce2faa150c28717cd0a5656a86f885272b542eb429195a21722145c09107a2044213bcdb9000236ea138c3b3073509b60ea8ad8804b0444012811684d301dc0384265930e262410142639946087c65242619982330c0b9c17315b1097e6588b2f19650406667822319a103d607a8c788017002c6448c7904be002c13e827f1912040461c8c4918b6002c6458c7118c9097e6268b27189d040663c8c2f163630c2005c28b020209fc625827d187a09dc6168273183a098c130826504d209b412f800b1f1e3e345d6400b80162eea12fc25f179109b61368bd284d309a45f0426584ca2fc2130c2611801098e1388c0e820309fc13e826b04e609d462f8c61189a313c6248c39187630bc6148c1718120404133826317d22fac5f28bd902862f5a080cbf902022fca145cc7518c90a1e1438bd5042a2f5a143c26317b109fe61f8221188109f61358277185509ae13e827f04d6099c1318bfb17fa2fd45f48beb17ca2f6409e8bd684ff09d4605427d84e6306213bc27704ea09c4606427784e6306a13acc0300063012139cc110432304a138c26104d62ffa130c26504c22fba132c26904ca2f7a134c26d04d22f42136c26d04e23e347c58baa84e3002c5dc426d84be2f1a135c26104ce2fb2130c26504c22f72132c26904ca2f3a134c26904d63e2c7c48ba884d7002c5db426984be2f12133c26104c62f6a130c26504c22f32132c26504ce3e247c38ba684cf002c5da426584be2f0a131c2611796098c1328f851f062e8a132c00b1761098e12f8bbe84c309841318f871f0a2e92131c00b176509865e0825f95a62ef2005cacf175d00260048b65001508fe0048b63001508de0048b61001508c60048b5f001508960048b570015001e0048b41001500160028b03000d088e0028b01000d08860028aff000d000e0028afd000d00060008afb0005087e0008af9000508660008af7000508560008af50005084e56a8ad115dd08465698acf15d9080e5688ad515d508065678ad315d107fe55d800a83f72ac400541f9955e002a0f7caad001507b6524800a838f291400541bf92ca002a0dec827000d06be4128006835b208c00341ab903a001a0d4c81b000d069e40c800683471fc400141a18fda000a0cec7e90005066e3ef800a83331f6c00541858e1a001a0c1c70b000d0606383800682ff1c14003417d8e02001a0bdc6d1000505e6364800282ef18f400341758c72001a0b4c5f9000505862fb800282bf17d400141578be6000a0a8c5f10005053e2f68006829b17a4003414b8bce001a0a4c5e3000d051e2d98002828b16c400141438b5a000a09ec5ab000504de00385a9000904d600385a7000904ce00385a3000904c600385a1000904b6001859d000104ae001859b000104a600185970001043600185950001041e0048591001504162c4800881ff15ec00440fd8af2002207cc565001103de2b1800881e3158400440e38abe0022070c4ed0011037e273800881b70f8c00440d787c2002206ac2bd0009034615d8004819b0ae400240c5856e0012061c2b5000902fe158800481530abc00240a7855a0012052c2750001028e13680088143098c004409f84c2002204ec1850009026e0c1800481330604002409782fa001204ac17b000901fe0bc800480eb05dc002406f82ea0012036c145000101ae053800480d30294002406581420012031c09f0009018604e800480bf026c002405d8132001202dc0970009016604a800480af01bc000405580da0002029c06b0001012e0318004808b0184002402b80be0012014c05d0009009e02b8004804b0154002402380a60012010c0290001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0xae62ac8db4855f0be415785831b490abe2ac8db285570bd415585831b450aae2ac8db085430a8417480b119720b7a150c52719c90a1e14382e705ae0ae465b42878a4e338a0ecc2af03b214b415582870542156a2bec6e715b513d63b987770ef21dd410984ed09e9143e57385450a1d054e10f819502d6054a252ce771cf212942be459187561642305cae3078e1582304ca2b070915be2a2856e879b0f341cd4605843e0fbc0ac815280e30864055808b00e1180e10c808f00e11806112892f12cd17f610c807700e100260048ac287cb00241f243d78aea0f5a194c32915cd17ee1ac8b4b06b517e6032805906ad17de02d806906ad17d61ae8b1906ad17ce56d874f16e21d320c3c22308e6059c0f1815d030d144e2898ae68be3143c57345178a2e2b9a2f7c76d15b917b63a58ada8bd71d2456d45e98ed62b72198c33115c1179e00087f2846308c45254005800a20a22c3c23f0b0d03ae0758ad6873f0e7c57145e5873a2b8a2f1c39b15c517863d08ade8bbb1e7c56f45d7844218fa2e7c8e315c10a560b9829484f3000413c45cb81262b5431345c991ca2b822e3c22512cd171610f815286670ccc5704335866a2b8219cc33915c10f9e11283e6866f0cdc57045c184461c3a2dec21900e103960728ad681df03bc56b40e781ce2b5a074c0e915ad03b60768ad6805b085401641db83b62b6215fc005057d13be11884ee83af075c56c40678006019a2ddc21f0da508ae1158adc845b08b456e422984522b72137c00704dd08be1178adc8b7308fc55c45b794ca2b9a2dac009158516ce52e8ae68b631e8c56f45af8e8e2b6a2c6ca6315cd144652f8ae688fb14445734477843217ea15dc79d15bd0ac6004858c84eb11dc23e8af081630aec0588c97191e32340938ad6816f02dc57140b185622b5c6328c6904ea31340588c4e8b5b2b9c54e84a28b57154c0b882608b5302ec05c820087330ecc1cc45a795b206540b5826c8b4b2b640b281e303bd168e12a8049022116861fa82008b3f2b5c057812501d1167650c8b8f1421156e2ad8bf68a7314e47aa459b8a723d4a158c2b1190514b62968c2283b30764619459995ba024412a82268b2f2b84401894311c1165656d860d0b272b6c3bb874a8b232b841d9880311d1163e6b1877b1ac9162e73b891d1cf11626431803d15ad161601282108b07367c12e8d9c8b0335c46b98d631aca355c59f8d4e8aff38a444c8e2a8afb24c4579457b8eca2b721cacae3072a2c841cf457995ae039c58f80e48adf0a9c234456982e2119a2b3ca2709c9159619d84f5042507760ee8ad88ac729c45358af28ac30e6c5a683948abf246448a8af28abb22d4192c32515cd121e56b80ef160e03aa159c4db031a12aa156c8350b7e217213fc7130e32080a13ecab50b95097612e8ad884d700c40d942638e361c74101426189c2121a12fc2150b69046e4168a2510c9040656d874f16fa1d2a07ac1151632046a079c36506c22bc2005c25f0aba04041308273197e098c15982ad001609ac13e827f193e32346508c4d18ca03cc6268c8d183e02f456b40f3984e30ec07a8c4d191a03cc61740f5989230dc6238c5d18e203d464242ad855a315c6328c6c856731941598c71190e002c650455d8a4e33a212fccfb19f2157412f8cea8abb09cc65d82e105da0af62938ce684e70af42ae82b1190e09cc1598c728abb32741588c8118f2326c6478b2b19190ac61398c6d18c909d61338c5284e7099c1568c5884cf0ac42ae855f04e609d42ad82668abf14b4612455d83b230d22adcbf300a22fd22accdab000e36b22abcde5000a379a2a6cdf3106237d22a4ceb307aa3ac229ecf25145a3c9a29ccf5108b63d3a299cf71047e3dca15acf7900123dea159c2ad18ba0ad40ec827d18710ab615985330a5a0ab2299c1d9186d14b660f8adb184201f456b452799ba2b7c38f8cde8a4b37641548dd6844f089c56e451595b629d4282c6e50e8d140e56c84d709fa0d2c280c16703c6077227ecad903ce010c1a341d9985e024c61841d59c4638dc71c8e291c5638745a98e1480eb2b640ea807503b113ee1098221042113de5738a7514c913d63fe886489db24fc49c8af289d71ddc3ba833a85070004162828289d3174c1094283850609e2273cadb0dca2b6c53a87c30e99139650c8b91142513763a68ada89a320b45128a1689933c1423d8f06898f2b6c0bf817d0e9113164d68b87135d130e25d878b075112f646f8ae089771e3c3c9833a89630c5c1888210895b022410844a59cee39e4219893515c1128e5738a5d172a2992245c51515cd12261a980a906b1121e153845e88bb25cc4ba820288b72a2456d4037863600dc07444598f6a2b5c01d80e888af20dc41c820280a3014456c440d88e211cc108440b881a102c1004453895e12dc578445191c22b82226cf0513c63c1a225c933126e084a224c29f08e2111e2348b3308c511166b182431ac9110e59881da8883345c695443f91d22b821fbc3eb07ed0f6e54883da88772b640ef8b33068d10e61d4885e886b3ce41188f3a886739dc1b48e788863095408d442f95222a641d4442d9c96397a215cebf044a3b02209cf5b0825109e1ca8ae2883b0fec28744158ede2b7211bc2371ec9104e11b8f6287c30f845704409952a2a3457943f78a46145a1f8c87910e6) (ReplayFast.packedGroup 6 0x1cc623787308eab200c4d9475392e22894371838e8e9f0c6c074473b8cca19f43338e990cd20be439d47418ee61d023a6cb6910c51d2e401811a8e93181c101474780fa039a3a2c31b023913be152844683eb07d4277474388ba13423a0c77915e501ce03985bc809b013435e473f8676084c406888c8e7b1ffc430427f84fe284a39dc66d1db20af477587399dfa3c3a39ac3c907291cce40b8a3b11190bb679784e31e610af631a8549046e18dc15e841305d91cc62368af08e5f1ddc109472b95c6178c5a783e28e53217c5c1886088ef181c23b417d82fa17ca393c46d099e119a391c7770c3617a238fc9a9030626c22f7c185030217ba38cca250e2b200c0a7c85d029e2192385ca2512d21c2a389cae110062a1c22847118c0e17aa387cadd0aa605c42cc470d914e228c579470b8d921b4a36fc3410dbd1b2e3658adc8e13085c10d826c8b2f2b8454385968e0f211c41f89b08e0b02cc05a8200845b28dc50f8a1a845708ac598822c8e0702cc05a869c8e03082410386848dff1b040ee46fd8dc627dc4d346fb947a16d237cc2a9121e0d4a37bca371442286a362c5230d891bbe0da8b2d03751bb6570828d06c60ce20c8c19104011bae1e380af07411ba638a871104050fbe1f783ed0401101e4c5840715cd1b9e0b685c48dbf05c42a985ab1116221c15484e308bd1b66543880313551b56109833b101e2232369c9b1135e1ffc3718212835b26bc0d689a88da31b8c2f546cf8ff2179a366c7af0e2e1e9a365c6190eee10545bf85e88d93277c4f08212880310041fd8a750a211b1e12e85e088872b6422183468d8b116c28846c38e2e289c50e45a187e61682360c24f04ae2bc235fc28104f11af601880b5031600b235dc2a504f10fde1fb8ae68d7305740dc46b795ce152c2f886b58412081c10046af850a09e2356c25d05751aae3e587a90bc11aa60f181e706951a9e0c782ba8d4709342f0469f82d6171234ec4050806080234dc1b1166e06ca348c1e303ce0842347c71714561392346c03903ce06da2b3c7170acd1a2e5738a7312e21442344c64d08ed0eee1dd894315c11a1616882d304011a0e4bb897904051a0640885e68cfb3a1474384331cd6393472b453b88de14ec234467b95ae03bc58980e88cf33b8c77a42f59da63a9c17a46779cfa3a4233ac5251cd918ce7298e6c8c63394c733462f9c5e390a315c2ab1c3118a67028e188ab3381470f454d8ab21532313cd691af918966b48d828c2f13ec6a946139a7a354a308cd3d1ab10c5e18b8d2a856f0adc684460f99de34222efc2b71a05176e6778d028b07155c3198e928aaf155c3188e7e8aaf14943178e688a4b14943158e548a4b0bbc3148e4485df0b5c2c18e3085af0aac2ab8e1a8557149415582d705de373a292c5251c0d0aae2bb82ab0c4e36522bbc53d0c4a35fa29ec5270c2e35aa293c4fb0c26355227dc4fb0c2234fa27dc3170c1e34b218bc2e50a4e3462172c2b705ca3412134c21904d10ade16a82b719e100de00c801715ae02bc01b4311862e227c454831109f508fe3e0823f127e28cc5428ab88a7329042ef4533956e1bf2143cab70bb5091e2bb824684cf099c63e82870a7a325216ac26705aa14cc63f4435886a14e231cc4350c7118d631a86388ce73c0c78a46719e023c52337cf031e2519b67808f128cd73b6c77846699db63bba333ce9d05f5199673a8e8a8cc739cc74546619cea3a2232fce731d1119767258e608cb7389471d46599c4e38ea32bce251c7919567138e3c8c970ba470842779b1209da324cd8b04ed191e6b08d748c8b357c6ba46439ac235da320cd331a9118fe69a8d4a8017002c692463d8016348a133c63d04ce315231ecc5118d50ad67b482b485db3d9c15a42e19ed23db215ecf671ed902c60588d0c854302c4685400b8162002c6874273854233ca058c63d057a0bb417080b104e632f231ec2a119ed18ee1508cf4856b3dac15a42379eba08da29ccf4d0a7118e67a585388b373d242cd46379e8e166a21acf23086918d679084348ab73c7c2ad45499e3a156a296cf190a590bee75782fa85f33ab417c442b9d5610ac2a48eb8885710ac76346339cf618c6732862f9ca218ae72086299c5a160e70b85578a4a380a174cdd505d10b9e6e982e685bf374416f454d9b9a0b5a292c2ef0a9a155c6e585251bb5155e2ab8de88a9b15346fb42779b3609da15ccd9905710abe6cb82ae8ab3364c15542ef8c4e0bbc2ac8d910b0636822acc5591b5d189e6bd86259ace185e6a886139a761846694860f9a2a149e68082e5856e33b216acc93050d0ade29e852705ca0b5465a8c91056d149e2938ce08a7b31ec299cc5118cd07665f281d885fb2f8c0ec42b585fa0ad42998f76856b0ad47bf42fd85fa14f42998f748a7b0ad47be4435886a3cdc29e8f2c886b10d47a0455b8ab63cd429e8f2a8ab710d479f452d8a5a3ccc29e8f288a5b10d479e42fb85f6152475e42fb88563b2a17cc2f90a923aea17cc42b1d910bd617a85491d6d0bd62158ec485d30ba417a85251bc50bd62ab8df085d315346ff42e785ce0ba42928de085d3155c6f742e78a9a37f216fc2df05ce14946ef42e78aae37b216fc54d1bf50b5e16b82df0a4a377216fc5571bd50b5e2a68df884ef09dc16b85831b510b5e2ac8db685730bec15c85831b4d))) (q (ReplayFast.packedGroup 6 0x1a22307c63b0c1d23fe042811691fb200c512885c91f729dc2c648f984f2080247bc803150e23aa47ace9905f11eee34e87ba8f872b9c45a8a770f8523ce36e85ba91e329dc45140b7816e2b5a477c117161a0462476c6670cd11f16056818b0f8923a6172831708821e2c67e48e79d02239641d8e95085508ae1158adc889b3b747738eff0ce618d411b87e5082618dc22685488bcf11743fd85e691c738a45a98e2a8cef19dc17a48e187a2013c08c48df905a28b450d40ed81da2b5a46ec6e5144e26a20a0c7310276050420648d395ba35342c78d571ad9234626b8465169622aa16acad718ca0b52280c50115b10e8e22283a315e10b0622f80bf08cd0a0614082c10f751e0e091812504ea0c6a2c0cd730b0235346ab46bb87fa1aea3bec7830efa084a463c48115e1230e6b188231ac9230604685bc917f02ac0568200917b3c3c74c8efd05f222c62a78eea915f1ecc51785b8915b135c22f48ab89ae119a453cae1051a2272089c111163e044a452c57d134d228e54f8a6691430aa42fa489d95c20ce4589833291370a34108488f81220d6203ec07d15ad22163ee8003042121e653b8a6690ef000c1b9821090e305b422f486f94ee16ba435c0430421216e53a8a6690b32b640ed8b0d03b9215e5158a1c8da7289436947cb84061a0c3e5409f813e03ca42ac25504d9214e2f0825d03bd056e56d815b10a51ed656b87b5006a03a2429c5af14e921462be81b6886f1ebc3da81b487b305742398436804b039c01284890421051e0a381a107b108162bf8e32835f21940a781af0425039e08f8087022d0186073806101d107f66888d1303fa0814108484f87a221360488352909306cc04a81b4908f048c0928af08d7f0a9435f484581aa08422fec08f0bf90b563ea82d490832b640b381e303b51fa611182128eaf2b8c1ce8b5107350bb640387ef0bcd0af61768eff0ce6113415e473b85da1d5c3f48e391c9238cc39d42738fce33fc56c8ceb0f1609cc6838d1a8ebb0bb43ae483f85da0af2333c7570ccd0bd63f4875705e914b6176852c88571d5c215463b8fce18ea2a6c75b0a990aae3f3875b03b20aac70f42df8eb60b7a173c75b05cd192e3ad864a85431f9c150483d8fce09ca15bc1d90fce0ada058c7e7016114960ec875b0fce149473342d78fce1d6c0ec82d68c5707643f3875b0c55185e3f381d90c2d149e3f381d90a4d0bbe0ec87e70eb60bbc72145df83b21f9c2ef45778fce07642bb453d83b21f9c29e8d7c862f1f9c0ec831685cb1f9c0ec82e485ab1f9c0ec82d484cf1f9c0ec826689f71f9c0ec84fb1ab1190600586408c7f002c31f46758fce1d6c0ec86748c6b0bb431a443585da10d231cc2ed0c71156e176855a8a930bb42a4466b8fd219aa334c7e90cd10be63ab82f885f71d5c74f82fa90771fa476b454f8fd23b6212cc54f09a60f2c12c8573056120e60b785c4905f0804414c2a506a500a60d980290371209e0b8822e904b160469b8d4090471e543c8821290432b6c3bb810081db03b458280ea8b9f204c3b345c98b9e2e0c2e4481f917222ec101481d89ae05b4136481b815e045a061c0c304210dd6570834b07c10c4671483111c550db61b6837515e101f603e8ada90330b14164820087372b8c1d5839a902b2b841d583e08ac31584571479f95c2393c219879e901b2b742a98171045111367878f11089a3bcc77c480b9e0a1f74783480583b21f9c67f8316900305c40ee439d95c60eac1ce47f5846e18dc20987e48fe72b8c1ea83cd073e1fc605986848fdf20ac417820284ff28ac13f47ed95c60e7c39582cb0e090e5e57182c7075a0e5a3f5ca25143518f63d78ada80171f9c31e800b0f1633f2005c2a100151fa676684071d9d1f9e658857d19650bb61768ad883b3076456b47578eae2b5a3f2cf6f05691f8e26a845e8fc32b84306893709791f7e573854507ed1f764fb89f50425138e27184d714291ae60f186b88ddb1e3437682108fb72a744bd8a668fb3138c26b8a1a8faf0a7c1b185f48fab323c0938c8c8b272b6c2ff85928fa31b8c3e5c7f913511f1e15383c306b91c8e3918adc8f8b00c401646d384261b4c3ff81bd10c91f0e5738a9f0b191f0654f855506b900be017804100591efe26b84aa8f5b1dac51287190f59002654c80088da32b6c3ba86d089bb2b6c3ba86e309b91eee15182788d6700cc0164073810601ca358c6b30d622bca3dbcae3059a1ec61e183948e7b0cec39e82128137117c233829f0136084239dce471cba39bc39d47ad8676084c3ff88648e9b1d3443247a58a8e1462040c08100e507de68881f71a251e8e0b3847307111e0e6b187831ac91e8656d87770c1a1e723cfce571cd63a023cecadb0bd62dec2f6426798ca099a3cbca7515b51e4e03d869085fb00f407341d985fa00f40ec478f9e0a27dc783478d95c201ec1b383e08f1734440f58d128f1339dc1bc8e788f0f084434880350ddd118e2318b4908cd1e162aa85450b191e0669c8d408eff261c3b3477d9ac61e1c6b2444b9cee112c73c47718bd205fc2bd4009947a00223b7ca2b14251db621f817508a11dae4b88803144a1c7a3b4c2a508bd1d9e3fb85e68ecb138c56c4763859e0b2c1004761910e2e24444475f8ba6221a3aecef307be19b477e8f0f05791d6e6e388071b911d5e75083bb1d45) (q (ReplayFast.packedGroup 6 0x1f6a50bc0910225282e3d78ada9413034c06781b482eb0eb45128a870b2e1644303883302e92816101861f8c3e1aba500c803144a2a1c4d449ff8dc626ca0d4c6290c5d069e0d481a7087d27f648d85c8938b2b9c53b85108a0b2b6c543850493172b7c38b85dc8e1b38a43868e2a8dd70eb43754857905a215a4adc8030979250604984768d032b6c54386e50b5d074e0e981108ab7115c3fd89730d0112763fd8680892f19b4458855a84830904108448d892e123424d849d09321efc56c49259cee0dcc73c48e9944a20b450e45b592b616d22adcefd1dce3c3c77c855b0c7121de73b8e790f1221dc2254451900611420d5c1ab0fc9130e26182128fcf18ac31747e591122dac446475d913e084a28dcae70a3614d428b41d98cee07643adc4331c9918de31b8412884f109c57142d593160b522abc9c50fc90af64e28583057a1d744a042f59a4e262c47442e99c7e262c69382e883b338fc4c58d27124a0bd43ad81d90fce155c748444d938a113239dce3f138a1cea402cd271316201241fc9c5107d18be71f862e8557349c4c589250555197671f865c885b38fc21642b793160ada292ce3f1316349c492852485af262c69382d68c57262c693862a8c2f262c69386168a4f262c69385268bbf262c2ef45779316349c2bb453d9316349c29e43179316349c18b42679316099a220cd27088113ee693898b09f5190669386408017349c0058d331a9519d671f8d271316249433a4237938a08da209c9c5082527e671f8e4693ef349c69849f39a4e34ba4f6ce3f1c9127a61318a1c93cf115c2f344c3901e1b545b58888868b130c1a283a88feb2b9c28b8b3d08f90e7e1f18b25073d1cbe3ba872e806705642e2402d806600b2213c3c7084d0bbe6938e3f13160b5c31788e305dd18e64e286390fe927964a382210fb924464e28edd0c663a1c47a88b112221132011c02305fd278e2a9892e8cd71b7433546258c4a0aba4e9c03b13a516b64bd85ac93bb187420a49db945a284a4eccae714ea14424e9c159139b13040d949cb944a25c450949c781aa027410846cd8f9a1b320b1c16302aa1712471c8e31c2927167ab85551eb118fe6938d310c7d16066ae858093872b9c4bd85b684831dec1208adc93732b8c41880b7078e0eba4dbc18f15b11a7e0ac869e904b2b746a78d5b104926d6573854b12cf2b9c4b385f0808b0114108419395c60eb44cb4191832606424d7c6270a9926ae1ad8b1d06b9267656b807b076e03b24cdcae30bca2d442f1499795c60f244cac0af0bc90b964c58c790faa0b924c7c54b0b31263616a898b989a02dc62749459a86355c4a24985907638824c0cae3075620d605785e2906720cc41a820292fb08044bbc08f06a525b651289b092cf2d6c24548718d3a0a9c43845bb8e3616ea14bc37312660a5a4a8c03d0076218a44dcad702422542426c55310990afe44d834b057e0842427c2a70aa6213a4b2c367010e17ea15fc40d057d258e048835292c30abc6b68d80896338a42588e2a8133026410847e986961f5c1ac808704211e4e1988065067105be0b78604855f249415742e9924a0ba22a6c9250a990ae649282b88c9324943244277924a09da16bc92505ad18ae492862a85df2494177474f95ae21243a742978fd2084213cc29704f102ee1ac835707aa0aa4446402d81760124016452186720cd414487928a3b1474290891492bf0a9c2b7807f08bd2566290858692a32b5c01a867a835b24640d681850425253e0b8846a929b0d7402f8352929715142aa85b6929325d447947e59cae39c433288ed0cda18d411b87e5082618dc2a48f0f1dfa22c447a88d99d0a19f42c58e628f0335c42c0858f0f01235e56d84eb0be5170e19d85650b861ca20bac17511b2235c0d7494789061214108482390462b6a454ce29115238aa4a2cd6f1a6e184a4a0cedd1dcd1f8e24287e2910b2b6c30385ae8f571eac3dc8af280c7018c10847e38906221226ac7e309aa24f603f8468927713542354935849a16ba497c171115924b63b28a3b123d24ae270891e9253116c29185b6924f02441e38352924b363c1268d8c816302c467f8d069247269c5cc89a889e7116c27985b692430d2c1ad43a187420ec41d28af0860b2b5c100870506090a6614c8278923f151c1a6491d917e09a248cc9ab170a26ba48bc64d0c9e080a48ac1e903ca2bc2130c26109c20a9c5ac8460922733ac3078d1b1a3a1e2c67e85da92232394486ce811d06162c73186309217207c2f34909919e26a22adcf0b0ab5191e3e682ba8c87191c3218d631aca356c6a78b3f1a9919ae53a89a88cd3193432782648ccf02dc2ee4585878e12242c2454f8cce153a17dc2fb0a9d0b7e17d8668855f0abc16f42a18542347a058c0b11a41153e2a7866a8b07153c776442b885639f474b42e985ea1d6c0ec87e70b050b9e173875b05d2384a483c2e71c1d20ee1738e0c885710ac41d42f99d360be2126c24d15ad1eee00887ba8bcf04ac2f342ed825a261c17648f1916a23c22e7c82b0b9d231e57183c30586179240ec19510391dfe419877e8df3155437c46ab8d562b7a357c6070d110fb61f682a50d5d15a62a385688a5f116c29747c580921f12140c403050112c644f84b111521fa230acf051e0e132446345c98b922b82141c3ed054a0a0a2ffc6150bfe) (ReplayFast.packedGroup 6 0x844046803f04010c9e44d834a855f2a3c53d4273882e107c138c1b9160a06da127c27313e5088e154894c838b16c45bc85dc81b738d44fc40bb95be2b5c571854515b61d945508a250176036c5128aa115de151456d8765105a291c50d899f04e21d94512882d1436267c4b98975148e2b6c5438aef0a8a04142b58a7b158226dc1318ad915ba12ec10c86070d5e17fc26784e1166611242d785eb01260934360833b04461e443c38229038a093c377836d0062221c1ab42718a2e10a4210842504e21d945128a1b12e625d448b8adb156e1f34547825f007a2b642f0824d0d3509c656e82710c0e117410a86b709de2b62138c54515de2a842f88add0412081c28b8765105a2b6c54385af0bd609345618271150e1d9435784e901261e4453d89b715b206e40e2880c84e32a3c53d40db905a286c4cf82710eca289456d882d143625cc5438a7b04c6181c06d85ae84e30fdc50b8607151e29ea05dca2515be2a8456b8ae315de151456d87651dba09c456f8aa115c62bbc2a282af105a02ec3b28a25143625cc523880315b62a1c2a281050ad629ec4db826315b2181c35785ff099e138404986c115ea0cea05dc7f50eca289450d897310062b6c5438a7b04c62b6430386af0bfe13840498af501750abe56d876515ba2adc547882d14f509c605783c7105a286c31385170be209c40488207041217ec4148327042a11743038ac884e31d9456d882d04e2181c5478a7a84e333ac41e80b10c7e27dc69b8d450c8631e4133891313e635042c0864915b6234c6c382b905ce1f5463282f51dba09c43b28a2515b620b450d8a870b5e26447838a471de62a847a28ad909c238542bf865b055d285e2cb8834910f0a9410046278eca289456d80af078e20b450d8973148e3bcc675883d016218fc4fb8d371a8a190c63c8267122627cc6a085810c922a847a28a870a8a29ec6bc82631b0a2b6453886070572138459980db05ce38542d7857f1322196c78382af04aa2b544108a16855f35e469b8adb1e2e2b746a688d30b1e184c6c086271d1a0abc2a689071c16075470e89ed1c6619744fc8a5689d31abc2ff809301770cec3f280bb05520c9c1a985c907aa24cc274888695eb1b8c4d381850bd51b0656c87e501760aa4223835301f203541ea83bd152e221c3608051087509c656d827115ba1d9455b8a8f105a29ea138c0af078e036c138839b0e25036e3b28a25015e0f1c57a8a1b12e62a1c082856b14f6098c3cc8ad908ee133c04985fb11de048c07980db0b912bd641885e5073a165a547ca250e361c744198a8e95df1d942038a25105a286a576c4590b612bae12e85b095d30c6c4774ae586362b4256ac545124e0a941e38091131e081c10485a90b4620ba4f3c71d13ce098a4d1c9a3133e286a569cae704ca2712568c07d01d92ace20383eb13890dde5598d6c85e30eb4178417782ee23aa06dc0db06ed0bbe56c8cff0f160bba567cae3159b0e9c2f24acb91ea239417d82bc8d67080440c86b29593165c2f14ac7878e042c1a9459b92e21faa209c4350a5a08dc2cd82e108260ad2562c3d113c12af61de8af0955706d44288aaa942f024450b805115792b0e3b187b095832adc55fc2630c8d2af61a980250552088c19d88888b0f12fc28f83b10496161a323c9170c8d2aee01a8ab98242079c0334ab78c3a1aba55ac71b04c620cc3b34ab38b1e353a558ca8704831bbc0dd857d135108f66b18d65047a0902557c189097526561e389948227024412a8112906b0f1c41a4a2f83ca28ba556c15904010a4e0288292955709342d7475d9c5238ac454875c94e333ac56c8cff0f1629c2102c20513f12aa670e8a78954702dc15d4aa18eca25c441687ea952f1a4448a83bd12992a3e22e8a1a95170f1c4f0436f86de0dde1bb8af0951303cc2fd473b9c2a15fc39d49cd807627321aec0f306b906ae0de81aa827f04fc0a04a859b0a0ae2540cf05128e3c1a53fc3c70bc920a62a28829040129f668d89f294f728545cd8a1091cf3c142648615087a03cc1de835c86f33b747318e6f0cca23b472b867d1cd623d476e855711623c14783878f089a121443b88e686ab021c1bc83548f771eec1004a799c6627e216ac83d016227dc6a385811a860b54538c5db088129b641887b18f622b8a522c03d007621724f0c08d06a51dd64168a448de70f1c2d485608b831bcc4f086e30eea1702535c5a9118129a62208d4294cb110430944ad869612b214bce771cf21e2414b45ad8b5a2b9a49bc59b082524c649885c6852f24dc14b4a638c2626ba070c0df01c206e2228ca7308a1297e2048a6694bb200c4b6473b9c3a1cea52bce631cba293a256c35d06b20a6c2564a5594e6299a529cd81055d29461ae894d1089293e73786650cfa23b4526c8f50cda22c477e8f0f1497152431c4a498122168a29bc53701f20d72523c9690fd507f66758e81121a1e24492862f03fa18a42bbc5770a9920fe05c808d02211ce639c883e948b25a451d87ea94870c8c39f821306762e243fe800494833c144f28f06947325c4361475b9cb239ac486875b1d0128ce13c8200945f09240da46f58dea23ca511c08711dd097e48b82030baa097a4ffc97b10af1c5c42b46f1900628944ff46d784a6045234fc6d70de216ea25dc2070d3d0d1625d8344943f0a1c2e64a1994ee)))) (q (q (ReplayFast.packedGroup 6 0x28945438ef315c63a3445b8157031e15ac7318cff1af226342a28d07150a29c453e82e7128a19e432d8a531c16241c0ea8e1d08ee197453c8f051e0e2b0c21e848309020de454b8e4d1556233452248918eca2b7c0a58ae703fa126445d88b904c629ea0a5c1fd15ba052c56d462595ae02bc4238af1049203bc074867b00fa0ecc25e4613907627b22bbca25105a286a0fec1fd15ad0bd6731873a83fb2b64270876515be2c3c246891115c620b45858f4515b23a3478b878b1a9a2b7467587d5015e18fc30583b30756380438c874b1c9a291c448877d15b634dc632898d0c1e29f46a088d303fa240c731890483fb15fc70a8ceb107a02c46a28d5b1ae20ae441d8e211c6e27dc00586450c96196c216878b18f20bd430986251c12387453c8e571ce2199467f857f1c2a33ac2bb8aff0c663a1c0fe8aca920b15fc70a878b19d6183c53e8add1a9a20f40588d471ab61e04005864315b634dc6a088d305720b9c32d8e011076388471b865d1af2294c7048e1d14f22b0c73786650cfa23d417d82bd11ca1d6c57f8a710cf1240e481890513f92c2e45d88b904c62c2a584c8bb1172098c5844911961e2442589c3a5077a266a588c3a90fc92c3e5738aa109ae2b62586cae7153a270a172cad718ca0b92585ca5b14212c2652d859c960f005c00a80190f0d1f0e71b865c8b3720b42cd4525935e163c56d41d98a4a076223bce0b03aa387432e87c308ed2c1656d861716091f0e2bf8a78829712640a587c301752c162c789ae8e7738042bf8e091c6e197439d4b038dde214449a4b019006217257fce150afe06a2375c2c70dd52bf657183a5077e178a57dc3ad118d2be62258e8095ef0f1c057899a8cf3353433c8adc95eb02342fd46198f6616c215ac619082908de11b82b48233021c08c49fd95ba188c3e687e509d617a21b9c3731141249637189a68f1339dc73c8789124a0dbc12486b90f0d0d5e1548356887f2a1c21f40bd817a0f9a178c03b05e124462468910911f0f1c447476d8b2e18fa21fc60d13f906be3b681af087d29ae1688a6b0d092bbe19d86d50ba60d0256ac9071c412b36104807092b3092c4ac4ac196e61052447c54b111d2a9639785f2951f18441bb457989ba1b44126807d0af1164e1048328815702ac2c94a638e5e1d424bbc54b12ed293e4698a5288fb2d7423e449d92e61272525c12708b1290e13385da93db38844a0ce3713ed24463b2814b15ae2b8c56f882d055e2b6c30385970c7d1e6e2a285f08c5329e406d88a90c52230c4d746fb91ca0af233ccadb1a6e163c531414b8932052a2dacee91df23c442a48435046e0ad449b852d1e163c341ef8edd0cf1168e70081d28b27023408c44779586293a226c04308190d863e288f886bf1d840a4872885ab0aa422342438b52168a11ccaa50b69074e2ac857f14f1052e2c98e0115be02ec2c587651e2e0414675883d0162002c5718aa10ad63d1456b8c651af2263430786fb151e2b6467f8a71166613843c584cf1c2a29f416a882d0afe351c6a18a850fd6190c173883b0cb6388471b865d1d1a2b6c543861f0c0e31e405787d509f60ddc5298e091c3a29e456186611a6e052c56e8d4f0a8e095429e86290c5e39647388e8511ea153c0e9899f0b5e17ac3cc8477012608a411c824315822bc20e9ce8511ea138470a8c791af2353c29e86290c5e2b742a384cf0ad6041476e89111162393422688e51d0219d41d183c703a60d84152809106bd1bee3b2882d14f5164e05d8adf15c61d9456b83ad15b6164c5478ad916661384057882d0fd6052c56e8255128227fa2c9ca25105a2852118c209063d052e4168607150e200c51286210da211dc3cd8799020216bc2c987730ef213ac4c88761148605240a58867046213b44aa8aa50df5250656e85470ab6181c4db891313da089c3cc894093db244c1648a870ab6086440c869d159a16ba2adc71b0ab6098a18fcadd04aa0c7a4bfcf050fc63c1a48ec583089a3bf41ef8f0f0ce6292a290cae1076e1482438c00f001a21c2485c00f0022247234fc129025a242a324c97f0d3d0b9e32482e684ef09dc173464b8c92192a170c2770c9508de11b82e08cbb27b432e4ac393da39724fbc9ed1cb50a8615089f6816302c44fb42b99b0e0ae24f9cd1d13e5191e3238ade955f191c56f4a7f95862b8a4ffca7f15c520d641a8ae288a3114457048b3947627fa24ec8b30939263e4c78adc8bcf04a42f342ed82560bb24b7c3e9031a12d43df419383262b8a1fcc3f9155d161e2b585868deb25bc37a439f873e2b8a40ec81d15b11dfe45c877e8eb71d6c3cf49c780d6271a566c57d10712b2601a854d8242079c02180668827104c2a645978756165a560c847077e206a36bc8470dae2bc252bc847103505fe54388330dba12ea0bec17f02f9293618d8114942f09342ee402d859200b20e9cadd078e02440e989f98b461ad20e9c3c703a5244e10382091031221e310847683a72b7412a809103a6263a3c8c18b0e730624100453d8a7a15320c9c2c3032500b60c5802c8d8323b47428a4c8d6f35e4529422f844e0174117463f906a2b8a313cd6d0c4913a65668ae286ef0ddc4a244bb944a200c4d444418cda1ce220bc4410c21104e69b853c87ef22c47738efd1df23c3c7858549082502ee05d8ae7154100fe073802501ea) (q (ReplayFast.packedGroup 6 0x2b5c45c88bb04c602bc26a84a70ae615b424888b5007e05cc0b680a11126225444c87c10c8e052c4c485bb049a24744a5857d15222a643d58029036609c4108803103ca07a44a6836d054a020c1ac40a195c602bc4cd83ad07661d2a01fc49f172a2b8c2ba8b0d15ae22e445d8263015e266c1d684d501f220b41d98b130ae615b446881f30e62001c08a8647131224744a5803f115a28a44fd82a9085e1f9201fcb9515c615d458688b5093e252c45682a50552247454c8a9111a215b42b98ad7117222ec13180af162603e44cd83b3075a20b426a81f30e62001c2538491143a28dc4f48301085e0f6c21c85bf103e087c42c80a1014609b43d6803e93d31cc4003846f075a0ecc5178915007a077421c825d0c322b6a041c08304011f06473831b0422010c07a81c1006a019a392c57d049a00f439281b2822b239c08a47ad80a2254c44541f395c602bc5898b95094e15cc2b684910f5a25c43a58a251006088448e84bb13620f741088481007a001c0f98851060210ba26acb9502ce1e8c468848512e22972145ca5112e2252a07cc97105162e545718575161a22d415383c3093e129c2b98b510ada124448e894b0f82111c26a80f914a2011c17f8ad7061a00ac1858a2f15e113ee528844686ef263431d8d0714fa350c27d837715b50ff61ff83fd0e0926a615283fd13c5264e516838e931705cc4d9898388ea0e22426c2a51099257e57180af075a1ec24a2cf0f0c73152431c491d8aea128a488c2630bb924261608690920b01cc348490383ce00d412048fb92860eac0d747498dba1d220c1c9a91362060c2b245a9878e1a141c6808d11dd0e7e57187b1073e0b442d448e7823e288a29ecd4f0a79238663c87d50bbd23267008afe9093101c1f584ba87670ecc56b43f595b6181c34041f787f622b20f8cd111a262b640fb81f080ff027403f8228812b2b740b2859880df01bc04a8858808b1bbc424804487e712841fa83f3093e0f8e571870507560f8a462c34b1139209e4628ae2825f0fbc2234115881a1cc40218253025e04523d8cae3078e266a36bcef312390e0641985e704050a2e14582cd15c50c1e5188b00855b151c1c0428b855a0fa44648ae715b61ebc18381a1117222ec37485dd11922b9c56d8307034222ec45c86e914ee1ebc05b841b0b620974027828b161a2b72183cadb0f5e0c1c4c544db881a0a74234430795ae2b8c05b830711922b9c56d87af0c9a2de426d88b90dd216c226dc66913890e961e1804714a10c1e1e4804f055a136c3d889970ada15cc1d282a7104e14ec17f83070dad224612688909193232456b4891809e14165758114887320b421c4399912209b2156ca2715b60ab457387af0a2a2a1c372897112121442156c717144e238456d87af0a0a2b5c3038ae3032615d41e4866710060e6415648e1944e2b6c54386e5100626a246fc7cd0f4d231e1d68705118d2336047858c91932b8c2ba87b08f73096c15841e18d2207822f7c185158217ba180c7b90601231638283e2917f181c28248a98c1a298a2d3c2550b4d228e3708aa4912302840ed41a195ce29dc0d048718aa60a9c4a74827809e2b8c1e184db0f460a9c29d82ff15ae013c57183c30f6202bc18d85730ada2c4c47086d7010e0c34108478982e222aa0f8c1f104210c0649f83008903120423d8af0862b23ec573430194de16e20e6c2110602011c17f41cb95ba08240e581cd0629065e1878a04832b065c0ca477d8f5e16c23a7cadd04aa163239ac78b14f919e62a2895e8caf1f242d843e7824a0f9a312c1671155173e57182cd0e690ab6156845c8b1b2b742a38171044d15de56e8547104d12663d785dc80eb01d452644838a8a21c2231c16708e6118a1fbce630eb619f447282f907ed06560ca820088ef013c1e4889905fd10f64b888a288371ebc0a541fd905a28944b489e883ab34dc6a08a8f15b5068e4c185ce834316345d0851082f702bc12a8091078e00920a5c5dd16f216c2083c1a30342286a082ce150cb6195c7148e2b1152388444f883b0efa03fe6b682b881bf20b456c84e115ae2b7c448814b03fa12640828ad9087a03fc70a857f0f1633ac41e8765145a285467f8d0714fa2b746a680b11a8e356c3c0800b0c8635e454282e70cb6237c0bd871d061e398c0d1826302ae3a3457180df16163d1478b8adb1a6e26346a08a7111a619e45298e0b120e075470e865d14f22b0c5238803150e3bcc2a2810715b62a1c4018407145a13044c9899f083617ac22384eb055222243a58729118a0524002872e820f3b741bc84771c9a3c1478388c9119a239c2408a45020e189221ec57f0eca2b7c448814b03fa12645858f451e2e38540828ad90f16353456e8ceb107a02c40058adb1a6e163c6a286451ab635c421e81fd0eca2b7c24c814b0906398c45b82ae890738542bf8add15b6163c6a68ceb107a02c469b8d451ab635c40058645112207f45718d79150a0b9c32d8ad90f1626343078a7d1a82234c52989071c4238dc32e856b1d1a1d9456f814b09322c2c7a28f17020a291c1578a7b0aee2a1c7798157031e101c4cf84cf0a8a0f7c2d7878914e21124126865f0cf2382c70e8a79158639bc33e88f505f619b431a82370c6e15247878efd0b0623943ad8aff1c020eb401d828313a622fc3a7443d9dba291c1578a7b1006) (ReplayFast.packedGroup 6 0x5de41686e502ee24fc49c818514ea18940ff88030dca25c44d981fb037a066c0cc838a837b2bcc0e38a3915bd061656f87af0be505de53a8625068607fc40186e512e226cc38c8b010e9a06f40df8185042618340bb41bf900629d43728971136618940fc807d15ae07b417e81bf0b222b8a17ec4e705f907b64018a750dca25c44d981bd0c4a07e4306821313e21f74364823f03da2bcc3de8adf0716271436187c90eca2b745148ad883ff25c453381ff0d862b7a1a1cadf0f5e1c5c33341f983da23ac3a881f9037e0d0a312cadf0c4a25c42b3462595be22cc57188b911761b9453a8adf0f5e1ba433385dd0f620ecc56b895f146218944bc8683028e227a312c8bb11722b7c374814b15c60f1c2d8825d01ce252c1c7862515b1227e2df8306902b2b7c38b87cd0ef9200656f8a0b029514464b885108fe32b5c08f899c8ecf2b8c1e38ace80d701ac0b382108ebf2b841d583748eaf0b4408a473f8a8a1f5a288ca750a211c8e391873e8d8b117447446b9875606722b9c2d305a215cc3424629946e28f43a0462587d2135c3d184490c4a0c6c2d0c04301e915ce0b680328a570b4c3e24529970a218a27dc897068100ce10085a1006513de44b875e89b32b640c5825500921692266cae70a460fac09d449d8fde1d9a23eca790c52227c71443f39cae18d21f2c4331d010cf6573897109ed09e654f8278864320dc24e428595ce11f42454279916a25c452a41f582e605c42bd40bd947e02f20dcc0511081067656b831b09f608420abc573014d02f64ae83e4816b2b6426b8800814f0f14158402f82ae1c5c56c89b7096a012c5708ae3033a2b8c1d5878d005e1c5c25a8a0d136e2b6422d85230a522d142958ae7125214442aa80a70aaa2b8c38b84b5136e2b642b984d9078a0e544cd82b105a2128405b825d04ae1c143518add02da1ae43c38a9d0581029e0fa8b4515c60eac3c684b5016602d42d0827915c60eac0f186a903ca0dd40608ae115c6205403b852b168a14a41d5878d0f0e06e40f48915148e22dc1de80a7017909e6138815902ba1a143828279042107d645b891504e215f40ae8375042201f403b8935037106761d586ec82af00bc570404b82ba078c138402f95c60eac38b84b5136e2b640f38b0704e20fcc0ac802f0e2e26dc25a8ad903ce09c40ac8ae307562c1c124824b006a28345038a0f08b609cc3628b0300fa055c1f0826300020674382875707aa0f0c1e2888d01e6226426681f4805f0a14017857309b20f1425587f1133500be0ac824904962b8c25a80f3099a012c03b832101821a143ab802f067a23e2142c3ab102a0ce403b80c1050a1a140178200809705641d58331050a108c38281f5009603b20dcc4b5037206d4208815900621a14519491195ce207c4e24651831a1efa150c2a11a2202c441e8ceb1676344a148c0b70ca1060e56b803d0521053e0a7818291f70eb447d417582ea2b82061c0c315ad0dde3e686a68147098c0514317862e0dda463c91115bd1bce4638ae28de31bcc57146a5950e1bc231ec6a515c5145631e85148bdf12d44c9416582ca2b620c0c1810bdd21c6270887092b3106c56f45a78b4e2b6245bcb1315c50ee61dc8958910f22dc44345938b262b9a3cdc79b15cd186630c8ade887f10fc5704839880a081c41c451195ce16dc5cb85108fa72984573404d859e01320a5c14b15bd068e45c81a284731f4c11c461f916e187a1e6c3b30799291e55e835c945321242b44a2384ba1f341134a0589de08024feca2509c90d363b28a3b0aa60d324d5ca3b11d115462a9844883fb28ec0fe453f8aa214fc48a47c1869626aa36dc6db0f8121162b18a5e893325c44ec409989322b7a035c1dd004e026202fc06b00be08a2338cae307aa02bc4cd441f94ea16da0a0cefd0ce104fe211815d083e22743c988448273050409f81390819030e57083ab00ee27b4076833500d2030a4f6cae1075601dc19846c188e2035476e8e770d8108ce035805f0465009e0ee802704d927a618d823b108d03960728a14929b2cdc0eb493d86ce0cd2352c3ab132d049e09386a48edf01dc566451580fa145214ec69d053a24aa31bc7170edd18d6738866511da19b431a82370c6e15247878efd116223d448ec4331d0922fe45f8ada9217116c53a87f4878324f422f4125824a0f0408b48d18aea2b8a44ac35103ba009c04d44db89b6084213dc27b05310dde1bb8a528f831ebc3e043f78cda0fda442c07d0b5d1896108840d0c4921be03e863d0b5d1f064378ada8f5b2b64348821102ce21623d5c17104aa08ca037c06f036d140e56b81e30d220c6c27dc07b01d905960f1816503b9046608f811889ab01dc07644a7855220441a9443983c6079c348829f09f50ed6046890a875f0974281439984ba1a8a04acadf0f521f242f0402595ba024412a809500490ab656d8a87110a1a0a09dc2ad15cd03965cf8a1280cb2b5c03d83b50276039202cc06500b20d6202dc06900b60d62180c63b15b233fc683873484bf35044128d5d0f0107ce00d8015010e0d2c1ac4115816e0eba07cca2d145606e201fc971007e22e445d8263144a1392051c45704bd02861e182a7129900fe57183c7007d020e0288398807f2e545718575161a127c45a84d5007e006414f828b088e252c4b8403f893e2e545718575161a))) (q (ReplayFast.packedGroup 6 0xecc418814311f905ae319890c81bb003c56d81a304061892007c00f15b100ce0c88032804b0eac41a400f804a234456e854b016e2b8c21383c70e02266c2cc816b14d6003c19684550a31003e56e854b0122009457188d1016e109c380816b14d601f43428599078e266c16882d3106209542d38ae103462b6c53b8ad70196036406e83fb1046047432786950d2602f40e581c306561b7c0dd857d001d10c60218430804b2b640128ae1016e2b8c1e3870f0a160e6c56b4025947625ec012870f0a162b6c4dc8b0b10f1169e56e8ad715b21c3c28582070b4d009656b8a9b153a2b742d98555016e0094285809115c6109c1e3892715b202944fc40258b662a6c54e8555016e2b8c0128ad88b771b6c56d45b38c9a2e8451d85b304c616742d9864d04c628ec5d088d11372287451245b394b22e8440988370d9d169e1048a7e804b0f1c012453991a20682294c92d15b1135638b895885472b64270817105460954027894c83ab33fc150800b049e351c321898d14e2350c2c08a8505ce196c32e8e371c42241c0ea8a52898b2a1c4ad43e59c9e2b8431983e488ff2b5c38284d487e31ea42d9437f95b62a1c0ac857d1006289449143698c1a1ddc48d85d686bf2b6c306868086b72b743e686ca868b1c7c0d74313912e0d7a043c27115ad016e57385750a2d004e043805b11dd003e56d85eb0b5e1ecc1a2400d802600340078ae708160c4a199c47f08b90a8e56c804f09c22152142c2a3125505861d987f315ad02e6518873c80d302e40348831059a0cec19988f902c202e40348831059a0b1c19d837f06822e2c099814913f61ca20b0c88d0552205c5458545094504ce10987fd000a0c8c49983c715e902e605c818d15b102e60348ae110620b3456c84d706760d0402880b90426000c4208a3b0e662234154808d078e248205cc831059a04cc51d86d480d328ec41882cd058e0cec1a0868500d21b540a480b91342269443040b990620b3419d888d13ae205c40982a906660582034c831059a0b1c19d833315b2135c47c837f0682014416887d306b620c416682c7067623e41bf87d312320ccc1a08b5100d2174409e82130daa0a143ff880f000a23545708369017101a641882cd06761ccc034435b8d0a06540b6881d03b609741f8835b00a2207412e8ad909ae05b40ed821f13a227ec26289ad15c21fe410185a715ba15ec0498621078e1aa42fd435b911a0aa440b89d70b4e04441e38ae10d520d6a1f8c33b0682174409e86d513f61cf2199c9cf13aa2232142c52907e1044636c8ada8173116c05c805315b629d414240b9866a0ccc1d9880710c501a610c8831059a0cec47c837f0fa624641a0805101720f1c04685fb0b7627445c589290426174c08885fb15b2135c12e82550af61a640c688d311de172c034862d0a720a4c001834b0f5a2b842448a730a8a2b9a2ddc2190fa620c4166833b11f2223440989d7040616ec56f49298ffe0014499836915c11f4e41882cd06760d0449487d3055221fc409881713aa275c0b08685151615144e147d390620b3419d8a3b1119058641882cd078e0cec1a086d50ba22b6426b88f900a2087c2d3881d040609742bd809302c21f4c2a2835292532df456d48f993922704446437f937e26ec446437b86fe0dec48a44ab858e15d425548eb8552204c4f148d3831a007c00d801709ae1eb2466c2d107d905be0b78200918b28d45108a1c90470f1c08b472b878e02bc4734711826e208a35bc76509ae29ea18acae7116a0c5232cc94d04d907b645881ec87e72a041f945f5808604721adc35b0bea024c2aa857a8a1f097c54244d395b62a1c32c444d95c60ecc39540f584aa1ada073c47108e60c6c1e380f501ce1132192c6b50649132e26584d315e1100e57384030a1d19663888ada817f2b642b4891f017e017232ac6550cb2238c71048bf8a8a1fa22edc98d0bb5227e3da8ae2912b15ac2b88af0910b0c6c20e829f088d1f2612787c914e2263242acad902e2215242fc01f0032231457045898ffe277c3374343868616223a2cae30d0a0e5226ccad90092136412a80910e891f766bc8a848d6f234c35b47c983aa35e452947bd9e8a14347a147418f9e1d023dac7630c790316570821106960a7c19c80c5088d026e013809b03b91ec620e88ee8f4f2bdc571404581d2018402247838f6a2214076431395ce15d435a83128ee32b7c3e685e08907138424147519ab635c237ac9eb13e22bca36bce150afe2aa22d9c7c90f4d15de5398a5c830b061457344fb8afa1a6a0dac31315cd01ae2e984fa80bb2b740b880270aee163402e806a807300e40f381b4844f2b740b8858d044e15542d946c395ba1f3431187708d07101c24789da8cdf26c45be89ac8c4b1c6c37a45118a222b9a256c3c3095913ce2aa84f28c23148c0cd45918a46152c28c44e788b61e1223fcadb0f5e22fa23ece8108f323d447282fb0dad10763c1847908fe211a1c5cae10a461bb21a6cae100f624f21a1cb8510bd0b56445834105a90cfe4668adc82d72b740b5898e865705cc0b5820104321ba4101833f069d0bf670481ff9c3a29e423e8e2a83f734dc30881f9931a29c20f6cefd0cde25120dfcad902e2135c4d48089032a22520dec21108920a7c2348a7312e2251c52e419b8a8a0caa0cccad9054a0d320c2c5450839) (q (ReplayFast.packedGroup 6 0x402038cadb01b234dc2a38ef304323c5c70a8c790ede1f54038808b0f561d3c0a38ae11c9a01f447787b10ef602c406480c718ca01742b9825f150a33fc07b840707d614247a28567150e33ac2f5878b062e11542be849915aa382c34d842d1c3a14f434184c704c60c841bc40f78e9e151c3d58569099e211c4f480f7091204ec13c45998cb22b6220fcd37083e2b6a10fcadb0b2a292c10f441f92c2107c2c78d4f14c916361bd869089f7093427d4585858e25a451d8831144a286a245c45b14ea122a2bdcae1051e148c4f645738f1629f214dc3c300320a6c3e0456387860b0c56744098ac610242db45438f162992293c255012202bc08e44ad83ce078c256437194621d521b5c69106d60dc448a452595ba1ad43a7450f8a8a0a9c56242758a8a0f44153835281a309d406883e689b32b640ee834702ce010c1a544d59aae03fa133c26713e633fc52141798c8205e20c8c39f07a6190c088819089971e0c56d44c79c7227da262ce39158512a671c865c893b38dc56140db8c56036a16bc2d70c5d1266483865488ff241c711447b9076195222bc83b1c450ae66b782b8883f35bc52942a185423512005c2a1001502c60588d4487a702c46a3439f8162002a1c6c8051a850da64c6860e869f263431d426784ce183a0bac3ab02e90d265a88524815b02b426c41bf811e06fa1a1c18d0ae50046008847e864b0c94573433f8f6a2b8a196c77d15bd0c76096849c85630f4c1584307898a2b82180c41f15cd0ade54188ae84ff25a44d5427789322b9a0bec18902f9094626a8ade843f186c1b4421591a62b620c0c18115b907f6098871083f30eb441a40d9931a0c044c6863b0162351c6bc80d904ee2a1469b825e817f15d437540299af233fc1508add1a9a00a44c68277060202fa0a1ccff0542093c06c8d7904ee2a140fc814283670f1c08941798c8605e20c8ca8504ed05e62878276817f02fc542414784ce18ea0a1cd471a861602099c9710acd04561fd865082232b746a6858f0ea103660058d470c8502fe6a38d5b0f01017663c87d5056d00a66a68add00161914321858f1a723512010c01d003e00642aa8aa709b5004e56c8013172a296c4a5401380ba234457183c715be051c52d8b95117622e4009821f103e02fc3f7802115ae234406e818d0926098c014814311f900a64638a17005200f439281b302b212ea014c0dd11f900861ca8ad680272b8c010805d11a20e7c01488b501b20f1c1c6868500260234469858481b3017457183c711a20e5456b40bf91a22b8c3758ad680bb2b7c52d88b91176098c2728a2480532b7c45d88b90052098c41689ca80532b7c12e8147004222d457183c714b2296c5ca88d100ba0aec05b800f022a1d5c56b860b0bc622dc01488d104ba017415d8ae300420f1c08a80b70bc62b5c2d8824d028e29642be8493095206cc06780d915b61cdc05f8701107229aa05fc5e9012623bc56c40298bde044412e8ad7076216c412683c7057602dc1968173005205cc169883104ba033c06c80bf0e0201c401984ba817f00f456e80bf012617a456d84eb068502fe1e388ef15b100a605f8add09362b5c0b983fb0a8a0b4c1e3845f08ce0b0415484bb08ea11cc56d831b063a03bc2f584c700b21ddc2758211000604cc100819102b200a2088c11104aa2b62088c5450af6024c2448ad9031a23bc19584ba817f0fec2a28251111e096429280f109962bc4233846d08f6044202ecadf117622e41314021917622e456f82630042245c02e825d05750176010881f042a22ec22b8adf1172098c0fe864715b22b7402e80bf0d6a26a40cc8b0a817f07f4010881f042a2b7c45c88bb04c6191c56c805d15ba115c2a2833f0b1a06fc585876503321ce405f405d8a1a0cfc34e402195be22e445d826314b600841fd8a2509c9008656f88b91176098c52d8021145a13942f7817912922b6a010cad9004209fc10f8adf117222ec131854515c601743288685060e1c040b8808f14460aea183cadd0f9a0aea02ec82d117222ec56f82631395008613f821f15be22e445d8263116a07f42a2850b11a20aec12e87cd15b22b742c68089004209fc56c8adf117222ec13182bb0f9a2b74285825d0b1a23441a485291611008621c8b0915b22b740b8833f0a8a1d940cc82c103ae0174010820084ff2b7c45c88bb04c609fc468882d139509fe56f88b91176098c0fe8a5b172a26e456c827f13950c16126814a85930b24182427f89ae200c512827f07f62b6c4a486dd131509fe3358ada83fb22ec56f88b903f905f60b68604828f051c52d88bb11722b7c374868f11a22b6c2dd834f0f5e2b5c30688cb119e05f4333833b072e20b43a6414795c60f1c56b80af103e0c1c45c88bb15be1ba452d88d1028e1cb44198a12828f234445c88bb15be1ba452d85dd028e09fa183c3950c1620d441883b30b7e0c1a282c24d0a09115629384548a7b385470e8204860b0eac162803b060903ae56b83bb01d5149638087a48a332b8c16184e888ab149429e439b95f62b8a158c25b0a8615c4158436395c60b0c3b341cb83962b82007c00f0ee90cb61d985e28657012c18d400f95ae003c57088d1016e070a0e5c363114d070e57183c7073503764a1863f15ad003e0078adb14ee03740b487da81bb2b8c1e380b711a2109c16380dd1336) (ReplayFast.packedGroup 6 0x236c2b2419b899608420cbc97111e106161908196810f289456b80510a8a20b4245818507d6066c308896708422b844b8801304f21f6413f854512ce25c451287d90c222b84009819b08420fac2ab8469055217a455a84e507d6066c210854509de119c0b68705025a18445708429084a259c4b7818d04d20d0c0bb8073010d09fe56e81b30ad221c44e789bd13aa1f94352827f0bfe0cea0c2c18512e2175c2a2848b144a12ec009882d08a206144b885d7100615142458a25002620b43ec83fb04d20d1456b80af08090d1606e834488a3272c50d814510fe1a7c3a480dd08a22b5c05784048bd32b84303876c810f1a4404345d795ae02bc2028ae084d30634134440583862b5a201c2d30d7906162eb8a250f36101c41681851436101420186f11006289406e887310c9175e5708ad7075620d21ccc3991135174638a885d0526287c0c1444d8e3e11343e387150fc21b4a220c0510eca1662117c8f511620af422088e50f1e2be20f0c22f03c11186028817303b5105e20b841e84ff1dd413f846104c516363c58a6886ff0dfc0a945158a2a26ba2c2c873110216122a0c5410b1e03fa2a0ca690a810e9e57083a70b190ace16682b28b9720b44e54519944a117450944ff90e6220427f43c9879214622c2ce2b0b0915066a78d570a2a0ae21e5c54107961ee22dec28f0a461e4a2ddcae1076e01dc26345b79c1204ea0cbc5d5032d1636570828f0a460ce43c9858c8b67063c0a545ad8642065a2d3c649042516862ab85ac8af705c41a8857a8b0b3854554457b954216622b1c43b03ce22fa2adcae102b20ce4346834a8aaf004c50c45178a8a0fac28b413b88fe04ea0d0cae7103e068229acae30aea109a298cb510e021642297c8bb0341145669b8a6489ff38ac70a861289f72b9c2a283fb0a2d0c06573896b06010ce6570828f0a460ce2263cae1051e148c19844b395b61dec2f944ab8a8a1a7423444a795b62a1c080879d09f617aa218c019002e0c6c0578430892b00d45128ad903ce1a6c0dd8495031e1392251c3e508f1121e203848f145a13921c2ca2d070909e6251801314cd07b6779849d04f239bc21986611d0a23b447a81ec88cb150429a8af0875f35e456c878b049e29a40fd841e870f12d4025431986960c6c2fa42ed84021a742e2819583a20e22096c3eb089104ae545802d0d3903ae56b848701de03ac01e8b0080cf1c6c509404783ce011c03340578a461fd2029c7b30f5210ba017c4610a8a119441583fb11a2000456c8449005e116c27f852315c22b5c3fb877f0552202447588ad088e2b740b6870500a625bc0c68343120a09ca029cadb14561e8419782130e5e1b842f987af15bd00be2308ad911a2066c01783af00aa014c02b812b15b500be468846103361514094812d15c200bc0ca805500ae0f1c25382ed13360f3c18c8358832b000456c819511a2135c2a283fb025204b44b7868502da07dc15482ed079e0f1c42c8965087100be2308ae115b200042558ad713da0eac0ca8331005e2b7c28a412b87f6151456b801311a204a409582650efe21e415486f9088e25bc2c38387078a04e407643af87f61514468877f055222b40b6868512dd0d9e1e38ae8805f2b841b383fb09ae1e8c2a284490f0e2b7c126802f075e16c2255c89d15ad12a63c6802f060a1e1a246c2df0cd9119625983fb091a12ac0c68ad888c311840d18ae111a2070c56b446195c602bc56b4149829221820b5c16b07c90da62308b5d08c90c7e5718575104d0c5e26b894e85330a641004269897212aa123ce630eb509163e1802b095109062b18ae284570a9c2a983d112c5074e2ac81d3098e395c0e2cef30c6a09e209dc941098e00ae4718e1c804700ac01140f78eca2b6412a817100861662078c1210b41035643d887510c903464188636811f0354068407986d227cc67f85da80e30b1c16182c5122620c440c87050b0a2b7c0fc85710ad60e446bc8e8d15b205c40388079011e25d44b98aaf063d023e10c871d08b901e6418891305860b1c40c82c50e0a161456f81f90ae215ac1c88d791d1a2b640388adb075a03dc04781c512262064162870501e2180c03e858501ee023c2a38ad915be07e42608adb0722020438b803b136e10e421b885100f2116c555407980f204ea0e2ca110eca15a409c8459038903c656f808f103215ec10c80f10e3a1c6c131830f10220c72078cadf058e07e4161808f01ee161456c88311226206416287050ae215ac1c88d791d1a01c456d83ad14221d942b4813908b20712047c0f712260b1c40c82c50e0a161456f81f90ad60e4456c8547043200ec1348ae1011e09a457081f907222b7c40c82191062004c07882630ab61a7c154897681e30b1c41889ca811f144c047832104c62894272408f95c2023c2fd80f10a5e14c41238557011e17ec078860300fa159c040854708722b6c54382191062098c4db87fb062e28943ec866f048215a43f1848504922084122822a8aaf289427242458f2a091218bc24d086e28b455842699226206416287050bf903de4188adf05860b1c0fc891310320b1438285850ae215ac1c88d791d1a2b6403883ad011e20c40b885bd04d201f4570831715b6151c07d87ab0e9e116407b4317862e086422786b712ee0c84131431784aa166213cce4d15c23bcc2ab40f78ef6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5612e8aec848f28c41b8838f08ea0fa43c4422f917222ec40f826311e5086e2bf8940842f12e4163839707fa1efa104cd79149d07e6571806115ae02bc0e18ae1015e2b9c13b8971117222ec13188350c160ecc3a5887311d107de5738a9d0601070628a8e0a830b061456e41999c02168c2ac84c4827b2324318408795c2245428e869100f60e0c19a4061810e2b5c3db877500c1021e030808715ae04f4104820715c61dd434283c7072904f656b813d15c22b8c1d5863e827b018451d8969027a2b5c57183ad0c7d04f6512882d1006052409e8b6b06b60704577413d900620b45128a3b12d203741ee813d0331070636486a48333215c2e841859482202c0f3846104e9018656b8ae300c22b841d5863e80c301840cc8087150e070459e81f70baa061430f86dd12ea28944018849097626cc23a87890ad21d943a141f783822b8c56b8051036507060e08add03322b5c57180af100620b451280dd084e23f43a58a45027a13ac0fb41c195c62b5c1d6863e80c32b8c56b806115c20eac31f4061856a15fc700834f073e1e2c0fc8cff1a0e29f41e986430baa174c5718e6303323a34779808715ae0144543880300c2086c1048207038235e453f8d371e2e0b8470a825f0cb61f744c287c3045e0ad42bf834f073e1e2c0fc8cff1a0e29f41e986431c02021c10d8d7905c2081c56b820914fe385432d8d3704be1f744c287c30332014457181c11e2e05c40308a870baa174c7318e8d042e110426887430666181c3e486d11c12112c70e865f14f2131473788d911ea0bec15e88e51d0239ac72b80251c9908be6a782951dba08bc67587c90bb6382417a8a651c3a3c14783878f03fe27d422584c51186197c73789af11da236446488f5048e1bea14ac5cb105a28941f585170842138c2b4421b810e2b8c0cc81f9056a200c54385d515ae2b743e682fd04360a540c6841b014d0a561178295077618fc56b429595ba20b42ea85d311fa1d2c0c1887309d617342998add150e20b45128a1d0d8a25d4303861d0da20a5210dc08715c606640fc82b515ba0d3c1cf878b19fe341c53e83d30c863804088864b0fba11ec2c78d4d00c2200c54385d50ba6398c56b8f1704362b8c0cc81f9056a2b7441685d5079e0ecc3a5887309d6268c2698742879f18fc56b421b845e1f24704847f048a086c72683ab0c7d086e76e8803150e38047468d37045e33ac3e485db1c1216dc5328e6f0cca23b410d85a31af226ba14ac29508290bf64018a87105a28942ea854515ae1434009817712e2172c55b83050d6e02bc474818d037221fc4398903037a0e043a58861003a1b7433583bb007a17bc022406190062a1c4168a250a8a2b5c7a287bd02ee25c42e583050d6e23a40c681b910e6240c0de874b10c202bc1dd803d00c10ad65718ad7075a18fa117c33311b9086e7798e5711b239ac11741f995c6066456b8051036602bc31f882d15ba070c21383b3075a2b8447e874b027a00f427581f790e6159436284930c0e129a0ccc71b056a06640c28ad715c62b841d5863e83571b0c391419995c62b5c0fb805115ae021c57181ab15ba070438b878b19d633fc2ed87c90412081c53f8e151a9e34dc5328d79056a063c38d8e8d03322b5c0fc8ae28333380417e824f069e0f4c3c58ceb19fe176c53485810fba1f2470a8ad50afe12741cf864305ce12643e185d315ae3c5c10d882d144a05c4103854515ae0144286859b154221fc43981990882110c160869f0e521d2c382825d0d22245c01e83bb0d46018210dc425004a39320fbc02515c1070620189a90d6906ae5718ad70bbe398c15a85d3010e1c5c3e4834f049e0f4c3c58ceb19fe176c5348581073e190c3ee82e70932063c7468ef315ae01440d58ae315ae0eb431f41ab9c0220b42bf8e0908fe09140d5882d144a2a1c3e685450ba61c6c0a28ae300a2004c4b883cf156e1f641c082630e120aa4404802f0fa207dc109817304e906ae7a281ab04360824103821714fe077c1a881e71e2e158c520849d0e7610942c28edc8357200c4168a25150e1f342a285d3031e1c5c2f487b707f6135c5068a07014e297438f81ab042608840e082748bd33d142bf87cd1cc6174c7468f170ac612742128e4d0fbe3b740f6880b148209d40f3846101bd177e57083ab0c7d16163ef8e4c838305cc4848460814f2b8c27d84d707f615142c3896f096a146c210842905a222ac138816d03821c1405388b71229158e2bf8a790b0a38741578e15043210f62418a7e884b398c73786651e8a3bcc1bc8e570cfa145c735847908521094740827103ce0a5a1e7c0130b362adc43f8380856b1c5c0a282b4873329d41e7843c856b2b5c57180af0c7e070c1d983ad105a2b8447e874b1086212c2e842758eee0ad2062c34d018901d656b807507320672081c4e110822b5c39f827507a20c6c45f8563006a097408186a30cf5175e56b82c90d7a1afc10043119dba07b216cca871c520c4416c8578896309342ca43118622006c71484b105b618343bb84a68acb21a44398a7a8aaf29a467f85de8917020434840db9e2e393c0998ceb19fe0bbc06d8e590c620f9421586770b69119e3568441142111460fc8ae2880b135c134c3fb04d10d1643e888114350d0e2ed8a68810f021c571414d9a6e1f9a0a4c14d029109fe3d0868109ba) (q (ReplayFast.packedGroup 6 0x9743518b070f0e1bbc2068187006213bc105816e80ef063c03a80bb000e2b8c0288077049a1a4c363857a80ef154c56b8ae107561e340288b07013e103403b882d0106044c3c3829f0aa204bc208840f04d5040e41689ca818323242c186311dfa19dc2da40bb95c6001c03a8add018201d456e87cd0b1e0d3c675807907a604446a68ad715c6001c57083ab0866393c1cf86430f160144731818f19fe176c5348d570a820b9c41680bb069e33ac03c83d302220e7c3218cff0bb61e2c6a68a691aae1504173818f15ba001c57084331c9e2b8c56b80511cc6082469b849914ca10b432f805f008902ee700847b085a197c04480bb12e10306060869306ed030656b830515ba03044c489870c8d038656b828300760c243c840c195c20eac3c68b07081a1394516804b0f0e1bb43af829f09e601dc09784470062104434d409f960e2b841d5837507c2078c0ae804b1082061c21d80e1097e137c04f40bb8106380457084331c9e1e2c78b8e630a463d0c69b8e8d14ca189c70485b71cde3a1423c879f0b4635e44d7408995ae1a4c3514083960e1e340e586ed0d220574081884080bf2b842918f430b1e393c78b8e631d1a02bc6bc839b135e382c29e813b0f3e39bc48e8478808b2b5c260804b15c20a3c14183ab0662072c37689ed008a1a3406081590d65001e03a800700be175404188bb04ca05c4416869308cd020e03a805f000e1754041869302e21a9c356869708821abc132859c8107017c2a9817115661c9c2a880750baa2b5c003830515c60ad43c38089017619343348ad30b3a161c3b284410ad2020c12b873106da04f205dc0510d5a166405d413d877a0d6202fc07515ba001c3e686930575001e003869300e9001e53b871d0e36207c3c28ab30892063c56b807500a2001c56e8171027a093435186c710a61a5c34886af0112017c1328357156904f603a871d0e36207c09e82650d321aba09ec00715ba2b8c0c7871d0e36207c53b87851566112456b882d02e227140898787027a01d4571871d0e36207c34986a10d321abc1e38a7702160aec0a2826304ca1dfc37c8278827b017c44741138372078c0ae810381f21f62003ca770e3a1c6c40f87851566063c5718ad700ea1f3455b86a304c609945698b0710f2161c5488a99105a1dfc3fb82a9088e11cc237846d14a20f141de891515e21bdc43686ef000e13b44a8404585062b5c1d6803b0982274c382804481b72b8456b8b07009600ec1db89cd0f2e0114376813f12960a7c2088446811f2b84260802d051e0b1413889ed155901d603a8971144a139203ac71d011e1c6c40f8ae115c62b5c1d580af078e25940c7805114ea25c44a587d715421eb4420800300ea0a4c0b480da81eb226c55087ac81b70a1c3298290811f023c4bd805115c60f1c56b811315ba2a7442d408f8266023c0c785ca811f2b5c06d808f078e2b8a06dc0af15c5023e56b813d12e227640fc850b011e2b841da873f0866393c2848a750f0a014408c843918f2051c675826707a61f54632838d0b020e7c32182e50f16044c6a68d570a820b9c387858f1dba3bcc7318cff087603d46bc8499038210b409d865f1cde3a1416f8ae30756040c1268d3705560254746839d067e23d440c8e151162380477e867301b5040e44d8aa10f59025656b816d0b8a058c572815a811f25c417e81f9027a25c44ec850914ea1e1456b8051023210e463c814719d6099c1e987d518ca0e342c0839f0c860b943c581131a9a355c2a082e70a161c3c76e8cff087603d46bc8499160a382c23f824515c615ac0be882d12e227640288a750f0a2b5c08c84390876094c12d825d02261c3c42d8f17045a025408183ad02920a7c047844682931e6438e8ad700a2046453a8785005a0eb42f282c503060a4413186530bce0a1c154829313c2000c13e8200820725c411680510876097442d8a9905ea166c5128aa11006098c439814908c2057c15e40959d1a1c3c5488a9915ae3bcc73186a3012a17843d983db0e1a1294112849d0cbe185473788ed0cda3a141fb88f511623bf47878549086a08dc49b852d1e163be477388e51d0239ac72b8e4d0e7e040c44d839d119208440b182c885fb289427242bd89ea105213ec1630421060e10c86070402056c373417d8a7a064c2d1413d95ae060c5708ae3078e02bc09e818f073a20c44e5413d98f2051c675826707a62b5c3ea8c65071a16041cf864300a22b8c0d98d4d1aae2b742c780ff05ce060c570827d078e259434880af0866393c1ef82e503f21e2c7798f171cc633fc21d80f51af212640e08b05085a04ec32f8e6f1d0a3a341ce88f50a9e19b415e85a30f3e239423c85831e863bf428585b502fa0ed433b889f02790a360258a2d0d06138c3d1427d95c20a343eb84e710bd060e56b805114ee2acc3c2844915c60f1c05781cf02320cd456b8ae314ee1e14559844900a2073c1e380af0232066c41681b315ba1c7417e87870422093400185950526176426e8a2504fa060c39e4335856a0c6c282878685fb210455042f58fd621fc36741fd9aca07f46b141cf815e29dc559878508920b1c3c884ef01ce073c0e48768858f0f1c057808d107e0d9c0e787a2857b130401d82dd00962ae415f8b4b0fd10ad602587a30eca0e120cdc69115ae02bc1d6803b09822144025832b0335) (ReplayFast.packedGroup 6 0x3bcc70a8add0b1e353478b8e6307be0104700857f130a075467f89410cbe176c7378a691d0a293c7048e1d14f21e7c17c82fb0cda34dc7468a6511ca26bc06040459e2e3a3423c404195ae027c5708add00062b8c1d5834f19d601e41e981111af22a140c8878b0866393c70a858f1a9a3c5c73184c105060a3c69b8d41149e33fc24c8ad50436176c2168e6f14ca197c74289af1c1614f43cf80db049a16cc746804b00be11e4376804513da3d0c020855b0401036e56b803b05061304570869b02b21c1407080da813f000c04f871712b1031645d8ab6813f000c53b8add000e027c2d983770f521ecc334894b04f22a4454c882d0dee014c27683db12a6222c33f8931114102ae0c785ca813f000c055807594ee25c413c894b15c62b7456b83c7105a1dac2e58a2510061c6c38e809f103e244455b88fb0c7e2ad428482a90df210e403a40bb8e36279a055c00315ba00265718a770f9a2b5c00383c7105a025404f814b0c3201b415d86690d2a19fc4a582790dee0024548805307b613b444585c705520d5204fca770e361c7440f8ab70f0a098c1328223063902564168a770f9a001c04a814b060a186403682bb051a19a434a867f0f0e252c13c86f700122a4402983db09da222c1b985c6812b2b8c1e38a770e361c7440f8ab715661e14131826508720c7413c82a90df201d65638074811317dc2fc80ec80eb042421d401f95ae02bc1e383ad00ea047c02c80ec800704cc0018ae10866398c00f857f1c9e38547008c65069e2b5c02e8c790ae60f4c0888add0b1e35343ea8ceb071a355c07f8985128239bc742839f0c8a192c32d842d0cbe3bcc6bc8a4f1c12387453c879f05f20bec04a800315c210cc7318e1515ba163c6a68c65069e0e7c3228ad700ba31e42b983d30222007c700864b0afe196c727842d0cbe1f54675838d1aae03fc4c289411cde3a146bc8a4f1c12387453c879f05f20bec77983df0cda022204acedd011222c40a0408980062b842198e63003e15fc7278e151c0231941a78ad700ba31e42b983d302222b742c78d4d0faa33ac1c68d5701fe26144a08e6f1d0a293c7048e1d14f21e7c17c878b1de63c5c67f8b05119218c469b842b05d20222001c003031e172a041c0af078e239c53b87851566073c22480430105000e56b8ae314ee385456e858f1a9a31941a7839f0c8a017463c857307a6044400f8e010c9615fc32d882d0faa3c5c731813312e22a842e5859b144a08b4675894b19fe1c6c38e8a3d0f160e34488881f0c2e355c15c8627130a38243e18e1d14f213147378663012a02bc1e388e7105a2b74559812d08721e8c3d6885906ce000c01a804301e22ae40b9809304ba226415e40959dba3a346bc8e630cfa15fc7008ad70faa31947798e15160a23243ad82f905f622c477e867311ca16d469b81d8811b382c70e8204803f2b8c00f8ae1011a063c2e5408d82662b5c1d680af14ea25c44a587d70a0600b401d882d078e239c07a8249049602340218ab90242132c42882db159d02363eb83c70f5a019426f84cf0fb20d745448a2d054a023413881550401007e00f818f0b95020e0e8808281133ba42c18eff0b6901de56b80f102420a5200fca7715ae2b8c05783c7075a2b740998971129615842f2883100ee142428580890032007a044c2c515ae02bc1e388e7011200b456b83ad015e0f1c0218037024202ac12680950401022655087ac80ef271445c88bb00ed020e3d1821080ef00fc13186b680eb00b40cd829f08e22a2c097401f878e007c14f80df14a204ac234406d8f52195a032c3c70fd100e655481ec80630a6c10840078eea01d4003871712b1001e4b8803100a2063c0038aa110aa01d456e87cd011100c651284e4800f2b5c571803115c20eac2198e4f069e33ac03c83d30f1633fc2ed8a690b02063c003897114ea252c0fc8edd073e190c779807500a2398c01c806d00722b8c4b88a7512960144032818f10aa113c493406595ae00ec01c8ae300622b841d5818f12e229d44a581f900a22a84032406d9c0220b43f58aa10c96110c42081e7095a35e470a85d30afe2a144c2865b148213fc3e18e6f0cbe3a1416f866d00ee13e428480c480cb05c45708ad70886210413683890582079c062825701c61a4407e8065122900e656b8ae300622b841d584331c9e0d3c675807907a61e2c67f85db14d216040c7800712e207e476e839f0c863bcc03a8e6315ba35343e68d570a820b9c041834f19d601e41e9878b19fe176c5348581073e190c6a68d570a820b9c03a8add0f9a00c457084331c9e063c003897114ea252c0fc8edd1de62b8c0288e63041212642e9842d0cbe28945508345030a385456a821b1cde3a1416f866d00ee13e4284884115ae2b841d580c503ce125401c81db00da0bac4f685d68107380441687eb154211ec216865f0ba613fc04181851cde1424742848d00ed020e0c7805115422104512807515ba1f3457084331c9e1c7438d897114ea252c76e8ef31cc6174c27f81851cde3a1416f866d00ee13e406281e7092a11842be82750f9606b44ee40779e2e3d0c31c8e8d117900c638e871b12e207e4488850b0e1e1c7438d8971103e01d455b882d0fd621fc55a4007820601d405d85d50aa62b5c0038ae315c20eac3c68051031e01dc203866904ca154410c86910876))) (q (ReplayFast.packedGroup 6 0xc42168e6f0cc63a3404e88310d6e33fc2ed8a65017626bc1f5808d0f46395c33e88771cd611f200fcf1700062b746a6858f19d6030400f883d00f20f4c088878b19fe176c5348d5701fe38547008985073e191417381050afe1f0c6bc8e8d007310cc731865f0afe380403c878b0bb629a46ab8e151e8a25847048e1d14f213147378e8508f21d6c46489af1a6e299200fc003018234dc675883d00f20f4c0888add0b1e35343c58cff0bb629a46ab80ff073e19141738209093210cc7a28f171cc6037c746800315ba2b8c0608a87003e3b7470a8ceb107a01e41e981110b1e35343c58cff0bb629a46ab80ff04122b541cf864505ce126456b803b07563d1478b8e63015e1fc404e8d7901920b640e0803881bf393c018842d1cde197c6bc8e8519d633fc2ed878b14ca385473189af011a1e7c746847880731f0c01c40c9950225fc2588036818f38542bf87e6803f063c5738545003d03067318e4d19d620f403c83d3022235343c58cff0bb629a46ab8add0b1e0e7c32280ff05ce03047008105085a15fc70a8985128239bc3318ae100063c5c7468d790afe38043c58add0b1e353470a8f451cc625847048e1d14f2395c33e8e6b08f2243446489af1a6e2992060cae119d620f403c83d30222353456e858f073e19143c58cff0bb629a46ab80ff05ce000c78b8a870176063c0018ae715c6151400f40bb9d1a39345708ad70f163bcc56e858f1a9a3d146bc89611a6e12640188a65085a26bc1bc8e0b02f900c670a8ad50435001e1d584ad03ce078c279834d0061000e003822b000502764ca8ae281072b8c05789fe800f1dd4003882d1395001e001800701062b8a04ac82d0d6d020e04883c70bf61aa412a8171031e07745504075851a07443d1400782662b8400388b91176098c2e540078b96001c57080bb05522b8c0018553124d001e5708075000e29dc4b882790c9a1abc0a886ab0aee20b437b859b0e2607bc51e84ec80eb2b8403a88b91176098c2e5407595c209dc001809104aa2b5c53b897104f2154c0b88ae303660f1c057817b109a012437c881b03c61ad43d5809d012e0bb410c88c10176020a029c9150dfd001e5708007117222ec131882d1395001e0018ae100ea001c5718ad71566014c040c255012220341e385870012027c024852680a72b8434540098122154c29282a5124d001e57183c7000602442a98007001222e41a982a9018a098c3e68a7701b616c415d82790d2a20b4029888a80132acc06280db138a02040c5800881032b8c56b858700060fe404883c70bf62134057855302e21ad441487ab0102027c2938043138e065404a409f8aa605c43938551063627a426f87a280eb2b8c0018ae115ae01d445c88bb04c6172a041c0c9018e1a6c0dd8487032901d6057825501ce02441e3881b0aa605c455980830aa21c9c1c4832b06ce137c25f81870476295a001c13300061dd2011c3eb0add000e4b88a751296000c57187c700462b8435482a707860d4c6bc84e115ae013c05780750216075c26c8167013e16ca055c2810de5027e126832680eb2b842198e6319d620f4632807907a60444542878b19fe176c5348a4f1c9e2b742c78d4d038204ec7378e8503221264216865f15ae02bc3ea800312e229d44a5804d1e2e31e40228b051e863a341b184790b461e7a011c02315c62b5c001804d12e229d44a5809f008a02ac03a409f92e2271445c88bb04c6172a022c2a7151602bc02783c309c2120c158869d09561d8c1e0853714a20bfc078830b061a094c44a83a080472b740018ad7013e2b8c0118e4f01be3d0c057843319d620f403c83d3022235e454281910f16163c6a68e6319fe176c5348a4f09320704216813b0cbe39bc74280450f3e09042d189af1a6e2992011c0df0046031406d80c0804729dc1e18965009e0a9c2708023129618f420382f30f462aec15f40df87a2013c15384e109060fac2a28679158a259426d803515720bcc3e283ed0401027e56b809f00062b845718add01be031406d80c081bf000c56b80230aaa0cf206dc989130e2afa060c04d14ee0a9c270894b138a098454580a11172059c0b68763025e0fbc13184db06c2108c18284948047013c1e180af0232013415384e104c22a2c0b3816d0ec604bc1f784db00460d8421180e7087210640e481b6813f000c57183c3054e138424183eb0a8a19e42b780a1087229441d280350a8a161c02682a709c22a2c1588ab90ec60c2c3dd87310832108c12481b08007000c3ba405f80f2176c5348a4f15ba163c6a681c10a79010653289af0119000e00180410e2e2562020c971013e2b8456e834f19d601e41e981111af22a140c8878b0866393c7798e150b1e353478b8e6300823b7467f85db14d2293c24c8ad5043610b4737865f1d0a0b7c02f809f15c210cc7318e4f069e33ac03c83d3022235e454281910f162b740208cff0bb629a45278499085a197c76e8e1515aa086c7378e8505be2b8c56b8ef30b1e353478b803b015e34dc7468a6511ea26bc4588e0b0a7a3bf43cf867311ca11e47738f431df23c442a48435046e24dc2968f0b1e0a3c1c24283c70ece22fc16e854c80bf38042bf8e091c3a3a3453c88f50f3e22c44728efd0ce616d433b8631119226bc69b8a6480830d3c675807907a604446bc8a850f16027c57084331c9e) (q (ReplayFast.packedGroup 6 0x1060018ad7017e25a451285890aea20b41e380dd10062a1c38c8a450e161cbc30684a709260e5200fc587096a0f1c0578575031a1e9c1ca8afd09360ac448a827102b228242d440098402102c0aa81528007007c38b800900822b5c0018add0b56101c51384e48007007c004800315ce2b8c057839b102a2b8c2a282a709c2120c022850f067e0b3c570809d08ee250c3a54041803e1c5c515882d01c9007e00f884f001100ae731802a806b0f0c026897c803f1e2c675800900063d14573877509063a34023800315ce1dd42a28ae3001202841e182a709c2120c56b801f07361bcc161870304f6010200fc00300121dd401a8ad7150e2b9c57182a70a8a0f0c1a98483144a200c02a8035003e2b7400d8065031e0ddc326851908ba05fa032c0030012007c5738ae30a8a1f1c2b880a10ad60dac15384e1009e2b1c1a34055887a1fb453680b300aa0eac2f884070899011e5708ad7015635e441e8add00f20f4c0888a8515c210cc727839f0b1e35343228f171cc638041708cff08f6176c2168a690cbe293c70485b71cde3a1423c879f0b4626bc69b8a64806b000c57387750a8a002415384e115ba007c3e683eb00460984231853b02e62b8c1e187c700ca0d4c5288093082a1dec03881e708da15c456b8139006a011c06b8af104922c1c0e4826e80e31e6c02a843d15ad00ae33e8e6f003b127401584c480370434094871d155d005600e801b002a2b5c05786b880cb2b9c2b5851f0a2d007e3ba800900062b9c56b801f15c5010633c81cc803f151402680448013002438b882d14560394004800300ca007c38b87af02962b9c56b868f080e28ac416871709c615a404885dd016e010457140658012019400f8009000605c4515882d0e2e2b9c2a5868f09c6101c3b485f1064a2b8c103807280cb1c5c40040418ae215ac1e387b0802f2b9c57181b304aa02441e3863f0092206c42680cb064a2b3434e40098eea01040388cff0006007c57180091a6e15fc675878b15ce01d441e839f00f20f4c3218d79150a0b9c700847b1c2a26143e18f451e2e3a3403c8d411cc615fc7008ad71dba38542ed84171c12095404883c70e7e3874032896514f2005c54081ec80e32b5c571800900062b9c00f854b04aa02441e3888f015e1dbc39f802d109a20bc18c87910d3a1ad40b140099c9a2b84675878b0082000c03a883d073e01e41e986431af22a141738ef31c2a3d1478b807700062b9c00f854b15c602441e38489109a223c12a8ae115ae05c401680090d6a1eac119869100760eb405789ff00e20b8c0c4843710a212ca03bce010afe11ec4c28e8d085a25041bc8a791c3a382467f85db075d01d641e807907a6160467f834280e702441e3824280832b5c0208ae300062b9c1d5801f07f2152c048876f078e249c24480ad040202940414065878e223c057831880831dd40018ae7003e2b8c56b83eb0102000c573801f15c62b5c2a5812d105a0f1c056800315ce152c1f581710e4e04b42c383f901220f1c44780af109a20bc35a832504322b3403985130f5615c403e869108b61dec04f85ed0bd6149c126857d00861034108856900ea08d43b281d104c60dbc07c81070b9100e648b8770803f007c3ba40378f5e04c409b88a2803f2b7400f88151a6e00dc2bf8e151af2353456e858f069e0e7c3228e0105c2196c0588111150a26143e1800315ce00e439f854515c60f1c0f981f1003e3a34515882d0e2e3d1478b8e6315ae3194057805d065a15cc2b384e304ba35042038cff01e2293c4708a8100ca382453287a303fe0c4201cc01f15c200dc5438add0f5e20b45158803065e1c5c1fa835f09ba1cf42df8518806f2b7400f8ae3000600dc5708e4f1d1a0d3c6bc871715ce1514779858f1a9a38547a28f1715ae319405780d9065a20542b3872b04ba01742038cff01e21cfc03280950e6a238454081f10f460f4c2c68edd0222293c5428499006210b431a8d370082395a01bcae30e2e1ebc573854515ae02bc1d6803b007215c42b5832d0ace097420389ff10621adc56b868100fa1d1c076819f006d00e656b8ae3075a18fa01bc5011109007e01b857f1c2a353456e858f19d620f41cf864500f20f4c0888e010c96196c3c58cff0bb629a46ab80ff130a1f0c00f80031e2e35e47468038803f00dc6758c650f16007c67f8a2509ca25d44b98ad700063d1478b87d51cc615fc70a8d4d15ba163c41e839f0c8a01e41e981111c02192c32d85db14d2355c07f89850f8639344a08e6f0cc635e43238a4f18f2382430b8b0503fe232433e875b1d1a11e201bc0bb15ae2b8c1d6801f015e000c573882d0fe21cfc35b8cff00ee1fc456b803b075a0c1401b8309013a037c3d6407780ee2a042198e631c2a2b5c571800315ce35e46a68ceb18ca01e469b8d41149e1e2c56e858f0bb6070470e883d07a604446ab80ff15aa29944d7808d098a39bc74280d90932091432f87d5075a007c05785451de63d1478b8c7900ee031c032875b05f20bec33686391e1e3bf445880c11db9012e14184c115ae0eb4057872b00ee084402587a30f22074416340df858a1e42060c3eb051e130429183d881772b845438e4d15ae00ec06c8ae3075a007c675883d00f20f4c088800315ce1e2c56e858f1a9a38547a28f171cc635e45428d370af235046ab8a4f0932) (ReplayFast.packedGroup 6 0xb04144837b09e22272019cedd1cae071454083d1023100ae103837e804f2b746a6858f09a9004e67f82ef0826358c6b281fd03521e543ae400d8ec2222c1548528800f015c573400384221a44037400195c600345708ad7004a000c24f80030ada2b5c00084d70aa6009c00980070f12094400bc255012202bc015400d802e00340098a3102ed00ae1e3841d022d009e12b81568027000c56b8001000e26a400983ff00660034001801308022b5c1f4802b031a200c45d88b9004d00ce570849f09420f8a013c407144a123c50082630cd600d40a54013800209540008553000e000c49782a902e2135c160878915ae2b8c019802b001a29d40c6802700ca14040df809b044220b401f8003031a00040b884d715ae001c5718553037e02d404d8221002609dc00688b9117620b41a8802b144a098c18280af078e03ec02c80ea807f2b8402983ab069601ec2fd833707aa201c1c9888b13f61bf419d4013800606340008ad7000e2b8c019806509ae154c0ab892f055205c41608789001a29d4468803f15c2004c0018ad715c600040068a75000e00cc2a9878902e2135c160892f0552055c0c6802b00ca234401f8ae1100620b41348a251352011c25a81a50dfa20e419d81af0e0a0f344454047822a25c43808349044e108455b801b0cd60e0201fc82d15c628940f481e50756016c0238a8907aa0ef4445808709020cec401892480572b5c57180010056000a01ac725014500ce4d48553054e16ac1ff80348057154c10a817a801f0fa40c681710d6a1e94019848b04e5001e00388b30019001e571803f15c2001c0128ad6800f000c00688d10602273c4ea89bd152a2a34248802b007e2b84007818d12d629d40008ad712da24643fc857d0dba245c13886ab000e20b43f28707056e0ea2015c03f15c2000c0c680010aa62b5c0bd82550122096405783c7004a078c09288230bf600ac0918365101a114c04b8270807f200c007800d12d629d413c89bd144a19ba007c003031a00042a98ad7007e0e1c007805302f5016e57188cd07560fa42988611040e0c7a029cae1031a0e1c1d584a8807f0fa42a9829f08e20c5a007c00315ae06341c384b507d200040b8800d14ee003c0068a7700062b5c0c6838707d200040b8855311a214e429788b915c600fc1318305160e016c15383c3051624ea007c96f12f620c413c89cf00d62b8c15982d105a6016c35a8033001e004c2c8821900a501ae000855315ae05ec57140698016190c69b82a080b714bc0d180bd14ee20b451d897b1386098c546814b118a1ea43d984ed08120ea44a9834100d617540d0864909861ac4300405394ee25ec13c8a8d0d56068c05e826302960aec46287b3108a13b41d4895306821f9403585d50d0e069c10186010b4d010e0488121008602bc1e3811c807f09540488ae3015e0494411818d070e1e9c0bd83b101a6033c29f86ee805f380470a857f0c25005e56b895f0005000601f800315ae00040c6805280032b8c0008ae115ae00fc0204001801a29dc00b800309ae2b7402d80c50036036c4018a2500d22894401800d14ee016c56e80c501b6252c00d87cd002e000c26b8ad700260fec000880314ee09e454c8a91005e098c03688e90c3210bc51b84ed023500063a9896d0cd605d41c082030552000422f846902e605b413a870501121f8a034c68b122208bc36e866b02e626cc1f4898280b7003453b803f002e000c26b8add15ae0f1c05788e712e209e44a5821515222a6403483fb01ba06f402d874a80d31a2c41a88bb11720eec13182b70e9601b41d4405b91322b2201fcad70006003446884d715ba2b8c5a883c7015e0e74570803f04ed014e10b8ae2805723440fb40178056005c570804115ad00ae00b8ae115ae000c5718b510756027200bc00d0b422b72006c017001a1c5c400401780562b5c00b8ae7000615d4571402b80a600ac56b800315c602bc1cb40538056014c570804115ad014e001802b09f6003422d87af15ba165401b80dd105a28ac2e1402b80062b9c2ba8ae2803f23842a1400d95ce000c00684d704d22b8a006cae315ce000c038801f005628940b883fb0a8a135c56b800d036a016c48585930e02045425b84af0f6e1d141ea83c5077a014c4b481f9147601a44b481f9147629744df839280d30e4c57089bf07c619bc40386ba80a706343c480e300a500ae001896f15c62b9c38089b4803f000c56b8ae300e6007c573854500060fec571805b08b62b740158071144a20b4034407395c20eac3d3406990062b8c56b800301ba02bc4328a450a6a13ac24984a700361834303845d029d00ae0388ad700562b84020cae3015e070a015c0730afe35e47008ceb107a0e7c6a68add0b1e19141708e150cb631e413383d302222a144c287c315ce01c400f8a251dba20b47a28ad71cc6200c06e871510ca22645648a41052e197c5718e8d0c7e23b41d587c91c9a382436b802b1cae23d47358e8111ca01047798496803f2b9c001818d00e201cc4168add07f6151426b8ad70fbe12d44b78ae1003e2b8c27d80a700c210a4210835b147609c40f585c1067601a43a5888902c20aa40b6846a803f01c40018ae707f62b5c571851b003d01ce03880030f6e2b5a038c00315ce15d4571406580a20d4202ac899112e2b244f24047896e0ee2022c7cd0d45)))) (q (q (ReplayFast.packedGroup 6 0x35040058e01004215c42b587d518f2393c6bc825f150a00bc2bf8e1502f2196c2168f4517363a341d58f1718ca238420b8e090dae395c738891d0cca11e41f288c908aa33ac3d78717065a138c3ac856902021074568402183862b82005cae30006101c5708009000214444ba89730756002c48b87cd0c46255c01c804506ee1164093805103f215ac2b8802080172b8c00080050a222b840018971001211442b8856b0faa31e4727857f1c2a101c69b8d7919fe0a843c5834f1a0e29f40bc865b085a097c5428d411e8a2e6c7468ef31e2e319447084170062002c01d8005105a2b843d78717065a18242718759005604040cf8302801733ac22a8e0b0a7a395c014802d15c21dbc1d583f90a46130414784cd006e0f6410e8299001500a676e8635002e3c12010c03b02e2151c57083ab04aa167c44d841d0b4a077c0ce84470a3a02a4290400b88620672004c82d000625d44b980010012245c3e68957155e1aac01c8a030f6608e427b81ab15260ea448787e480131f5463c8e4f004200146bc834f0f1633fc6838a7d07a60444542802f0afe3854014865b085a38046a6858f000625c47a28e8d15c23c5c632800b11c2155c6758a4f1c121b5c72b8e71123a19940048d3714c90086416800312ea25cc57080010076008448b87cd0c46255c00d8aaf0d5600e4022845d14061ecc1818689047213dc0d58a9312022c42010cae3000a3c5c00085110f163a3400189711e8a15fc67f8d7900421f5457083ab133e2664263886f19d6002a010cedd0faa31e41a78d0714fa0f4c0888a851c9e385406c865b085a35342c78ae11de63194005801511c2155c6758a4f0e2e0cb401881c104ba14f472b863501e22a02001c00309c22b8c0268e8d000200142888ae11c9e1e2c057804f0c7a0f24023883101a23804675824f19fe050c1518a251af20d3c1e985db1a9a019c509811114d2063c38e8a85149e21041cc847b0b6e38247a2842d08ae0014000851115c6013402385db1af2163c700804f015e2b841d58e4f0f163c5c17b82f3159200fc3e68623002a067454080211dba074c4d78d3714c900fe727838b0066168c4d78d3714c9008627083eb081a00840fa8368806b1c3c48989fe800700144168a251426063c3ec800302e20004288854715c62b841d580af0ede215442c80490d3a0b04281402b82e22b8c00085110ae215ac57083ab015e09543b7802d01ee21640b2869d006a0672001c001000a00ac6bc856719d620f456e824f07a6044454281910b1e353470a8e8d15c2393c3c58f17144a15fc4168a130cb61f64033818f0e3a33fc21683990bb63d145348a4f006200fc5718001000a14446bc8ceb19fe176c2bf85710ad63a3457083ab1e2e010405787d5007633fc6758e8d15c20eac3c584c1067216f4147803705e213a406680030016043c27e404181063b74571803b000200142888d7919d620f456e824f07a604445428e4f0f1629a45278031032238542bf865b085a163c6a685710ad62b841d58ef31e2e0e4416e82e3145e34dc53289af1c1614f472b86350992185407983e6807f380470486d71cae39c448e866508f20f9446489af1a6e2992015cae315c20eac01583c70bc500de1628ae10a4616ec1d38791011d00ae0578ae2804b06240b68858801f245c46f400982663d1478b8d79135e3a3446484a2800b2b8c00280010aea1442002c0010a220fec5718005078e0e52002c00515c6009412a80af00020b340048061102e00ac342808b159a003c51d8392801f0f544ab86710196045a004cae3059a0b440028701106200fc01288030a56063454380af0002135c0b88547144a157448f856905820aa401b843f03f2003c418802515c600fc51282d10a56135c00281710a8e0b0400487af0dca01042df88d70e51003e007825500aa1f8c445811f07aa255c47f400f801e1bf445281af067620e40b0888a807f00fc57140418e021b94543854706520ab4123402595c60094570403f800210142884037804a2b8a002cae3000200142ba8510800b173c0008add00a600145738a9f062900160008ae300a600140308817015e25a4202882d144a28ec44183c7062622244c08037123618341e68306806f1b24352833a800b00040298041000a246c30680dd060d0016571800115ba014c5438803031a28940fc8005006e1ecc01f88930f520cec3718057134e26cc4b880a680af2b740c087cf0de900fe126818d080a20b405787610e52219401e83bb1272167c3a380e9007e048c41684d707960fec05784af096e107423283cd05a900fe39286290bd500de0298a8715ba00dc0298add150e137201bc59515c6014c4018405105a289419d80dd10c900160008ae3080a07e4512882d00a6200c5438add0f5e1b94197803f000a014c01b8adc800b170c1be833b0646084c05c8b8912aa1d840028721038e27bc03684ec80a70104570403f826a22a2011c0231db9002e632834f1a0e29f41e981110bb629a40138e4f1a9a355c56e858f18f2185c31380311c2a002c32282e70cb610b4570805f007e319470a814c808f013c56e8255008e2b740b88230808f0a7456e804702e2151c2708189040e0782023c69d050a080201fce5707ca39c448e866508f1002656e82550a8e05c40c684d70a4a1ad4042808b03c20024435403595c2) (q (ReplayFast.packedGroup 5 0x1e6408087790ee613b42dc855f11ed002e56e8ae3015e0eb40018a870002087c01d8579067600144168a251426002c0028a25105a284c20380010006353456e858f18ca0d3c3c5805d14fa0f4c3a88cff11c229a40138e1515c614446bc8a4f15aa036424c857f0f8634dc00f89af1c16023400e8e8d075a02bc3ea8c79032e3d145438f1719d61f9c72c83c70a8a239c06481c51dba04b4025400d942a0abc1eb87eb0c0e221c67587990fce16bc72c89a313223b7478381c480170ccc40187af0dca0cb411f85bf0be61d0449c886680132b8c1d6863e800f00541d5869106360094008820080072b8c0578003080e001c2d580010a22001c0018add0012006c22e821915c2120c19f40098012393c56e858f1a9a00145718ae1000e0d3c1cf86451af20f2470082e10f16319402e8a7d07a604443ea8c790aae009c23d842d149e38242db863d009e000c4b88f451d1a3c5c1798ac919fe00cc2d189af1a6e007a004cae3000214440038ae10a46005431e84e105ee0bcc564840d06d2059c0b680c3067d001e727802100122b746bc80031a6e002c4ba8973122e33fc1508013049e2094542802f00d23804170802900122b7412a8e4f00420004002851115c635e4001840712e22b8469b800b12ea25cc48b8cff0542004c1278825150a00bc0348e0105c238542bf865b085a33ac416895702e2151c6a78f451d1a1e2c78b8587000e133439385710f9238242ed86d714ca395c738891d0cca11e41f288c9135e358c6b281fd088a0e8c3ca820d108e0efc19d800d023900a676e825515c6000c002897115c234dc4ba8973122e004c1278d411c9e38542bf865b085a33ac67f8d791e8a3a34779878b1e2e00542ed84171c12010c36b83f2801b0144006402195c62b840048add000214441d5803480271c5c04c400b80122b7469b8d791a9e393c3c58c79028e02c40058ae315c2002456e80010a220eac01a400b99fe341c53e8825150a00bc6328003080e00144b88ae11a6e1e2c63c8147105a33fc6838a7d1a82393c32080b10c8600042888d791c020b8470a857f0cb610b43ea81710a8e3d145cd8e8d1e2e238400f84171c121b5c72b8e71123a199423c83e51192004c4d78ceb0e2e182427180f7058208f2004ce15000a000c4b8897512e63a3457180010a22393c3c58f170afe33fc0048d79069e34dc68382a114fa097c6a08179150a196c216800b1c0200bc01089170d9a011467581fb0bb6107c70486d71cae3d1457083ab1de6005444d8a810c6a3b7429184cd041e061c376402195c6000400285110006101c4b8882d19fe00245708d3705421e2c1a78d0714fa) (ReplayFast.packedGroup 4 0x142888ae3001220b451286b714260f2c20385690c7e0ec400b400d8ae215ac0578547078e1c3c00b8a490a0e13bc35a400b95c600040028511001615c42b58003001202bc2a38321150e00340c782630432181c44387990b5e15f441c83c71492005c34e8a04801b15c42b5882d144a1adc5098407002e15a2005c00100062b8c190800b0e361c74131830f0c0e165c31f400b800200142888ae3001220b451286b70c7e284c1e583b1080e005c2b44009800600040028321150e2b8c56e80090c3e1f34311895704c62a8c1828a25100620b41578a130a3228f451b89750c9e175400780a307e2049c3d9803d01de19ec2af80e900fa0ecc25e4009801215fc70a8c65069e0e7c6a68add0b1e19143c5805d14fa0f4c3a88e010c96196c002882d19fe23845348027130a1f0c6ab800100063a344018a250faa31e40cb8f450b162a1c78b8d3714ca189c70486d7003a19846bc89af119239647388e8508f23a040b586751c9a33ac3d7832f04fd0026000800500062b747468d4d0b1e31941a7878b00ba29f41e9875119fe238453480271c2a2b8c28880091af2293c56a80d9093215fc3e1882d144a1f5463c81971e8a2a1c78b8d37003e26bc0468e0b003a00345128add000600041908a87147a28dc005871b0e3a098c1878607110e))) (q (q (ReplayFast.packedGroup 3 0x395c7388e8508f205ac69b82ee801b2b7400680050002000c30f883100361462006c00910620014001800b144a003401e872910ea29ea006c00b15c6002441880050006200c5128a7b001a0ecc06a400d800a20c45128a13080e2b8c0578009169e000427085110c7e15ac2b8800d083a15ba006c89101d1002e0c980098006000400283210016187c131800902e214442a38ae3015e09540068a25105a0abc50984e30a3203dc20385990ad20b04327810901f6285c114807f00c603aa006c00504c6006c22e89fc801700042888ae30012002c006800100062b8c190800f0e361c74131830f0c0e165c31f400f8002) (ReplayFast.packedGroup 2 0x3438b824f07a60444325878b19d633fc2ed8a69004e11ec6ab80010006063c5718009032e3d142c585111e2e31e43ea86170c4e382423f82451af23a3458281990b4619843ea82cb18ca003c270804f10821f5467f804d18ca3bcc3c58015000e15fc69b801905ae2a0472c8e71038a1b04011400f9c9a)) (q (ReplayFast.packedGroup 1 0x2c5718007076600044018a250012138443282a708ed001e00489970003000c000800d0e361c742d68c65069e0e7c56e858f1a9a19140058e01000a) (ReplayFast.packedGroup 0 0xadb15b22b5c56f80050eea0024151882d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008200400a000000440001000000000000080008400000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008200400a000000440001000000000000080008400000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008200400a000000440001000000000000080008400000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 82, 87, 103, 156, 174, 178, 205, 207, 218, 229, 235, 250] 0x40008200400a000000440001000000000000080008400000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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

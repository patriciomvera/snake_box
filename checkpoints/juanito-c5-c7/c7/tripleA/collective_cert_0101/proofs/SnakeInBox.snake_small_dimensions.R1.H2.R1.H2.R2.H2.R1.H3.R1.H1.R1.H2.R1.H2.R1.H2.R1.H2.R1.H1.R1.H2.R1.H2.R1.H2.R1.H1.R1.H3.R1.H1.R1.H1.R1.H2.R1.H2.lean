import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xdc5b124a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13365f4bc)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x106e0640a)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x15587a)) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf1ddc256)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x1546a1540)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11d633270)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xe65c5250)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xc216424819) (leaf 0x143856)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110e1a268)) (leaf 0x1b635c69853)) (.fork (leaf 0x1922a444885) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x16bed029c)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12964b276)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1b62744d88b) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 24 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 31 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe05b9370)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xba15429815) (leaf 0x139e6c280)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1338b6)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2b5)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12d8aa)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14b866)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12363f272)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xec5d1254)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14ce9228a)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13683c)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x12223c4380f) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1015fb260)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1776e72a2)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12de544a6)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd7da834e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 39 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 2 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 17 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xde5b524c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13f8ce)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10960b414)) (leaf 0x1da374668c5)) (.fork (.fork (leaf 0x11621441803) (leaf 0x188f0a2ac)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xf45e13c0)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15a6ad558)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11fe38270)) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2644b893) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe8dca252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x148689288)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x113e2026a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2744688b) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12f8ae)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1706d95b0)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x12be50278)) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 13 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 19 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 48 5 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 43 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xe35bf24e)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10de14266)) (leaf 0x1c234466891)) (.fork (leaf 0x12e23c43883) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x165ec4298)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x126645274)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13e2744d893) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12b8a6)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1378be)) (leaf 0x1c236464859)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x104e02262)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x17d6f32a6)) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x130e5a27a)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd9dac356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xdd5b324a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1346614c0)) (leaf 0x1131ed))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x108609264)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1857032aa)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf35df258)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1576a7290)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11ee36270)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xe7dc8250)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x145e84286)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1358ba)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13623c4688b) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14f8ee)) (leaf 0x17626c1d81b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12a64d276)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 37 6 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 60 7 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 19 2 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 15 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12789e)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13be70280)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10ce12266)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x2bd)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf7de825a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1626bd296)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x124e42274)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b22844c889) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xeddd4254)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14f69728c)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x117e2826c)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x12223c46889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1035ff260)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x17a6ed2a4)) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12fe5827a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd8daa352))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 6 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 45 4 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xdf5b736c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x137e6827e)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x18a23444885) (leaf 0x18c711620)) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xf55e33c4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14a8e4)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12163b272)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16e25c49817) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xeadce252)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14585a)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x114e2226a)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a27446885) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xff5f725e)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x173ee02a0)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12ce524a2)) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [68, 70, 98] (by decide)),(prev h 62 7 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 19 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 35 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1288a0)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x14167b284)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x134838)) (leaf 0x1e238468851)) (.fork (leaf 0x15222443885) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfa5ed25c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x168eca29a)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x128649276)) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4988b) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf0dda256)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x15369f53c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11b62f26e)) (leaf 0x1f236464859)) (.fork (leaf 0x1a626c49883) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x105e04406)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x180efa2a8)) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13e84c)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844e899) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 41 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 46 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdcdb224a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x133e604be)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x10760740c)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1847012aa)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xf25dd3b8)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1566a5290)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11de34466)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a25449885) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe75c7250)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf216424819) (leaf 0x144e82286)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x111e1c268)) (leaf 0x1b634c49853)) (.fork (leaf 0x1922a44c889) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x16ced229c)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x129e4c276)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1762744d81b) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 24 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 60 5 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 18 7 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 47 4 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 31 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 15 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 42 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 34 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xe0dba372)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13ae6e280)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10c611266)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x2b9)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf75e725a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1616bb296)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a8c4)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1422644b889) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xecdd23a2)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14685c)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116e2626c)) (leaf 0x1f23646b899)) (.fork (leaf 0x15e23c4380f) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1025fd260)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1528f4)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x13d8ca)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd85a9350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 39 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(start h 4 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 17 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xdedb636a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x136e6627e)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x109e0c416)) (leaf 0x1da3746688d)) (.fork (.fork (leaf 0x12621441803) (leaf 0x15787e)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xf4de23c2)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15b6af55c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x139842)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b887) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe9dcc252)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x14968b288)) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11462126a)) (leaf 0x1b235c69897)) (.fork (leaf 0x19a24446885) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfe5f525e)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x172ede2a0)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12c6514a0)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ba2744d81d) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 13 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 19 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 48 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 43 6 (by decide))⟩,(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 22 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe45c124e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x142854)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10e615266)) (leaf 0x1e234464851)) (.fork (leaf 0x14e25c47887) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf95eb3d4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14d8ea)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x13b846)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xf05d9256)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x152e9e28e)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x11a62d26e)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a625c49883) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x105603404)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x17e6f52a6)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13165b27a)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c22844f899) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 46 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x12681c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xa213424811) (leaf 0x134e624c2)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x108e0a412)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x1568fc)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf3de03be)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x157ea8290)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11f637270)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a885) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x129822)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x144858)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11361f26a)) (leaf 0x1ea35469895)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x16fed829e)) (leaf 0x10218420821))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13c848)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1422744d88d) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 25 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 61 1 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 19 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe25bd24e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13de744e6)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x10d613266)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x63e)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x164ec2298)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x125643274)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1b226444819) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xeedd63aa)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x15069928c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x118e2a26c)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a626c4a893) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x131832)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x153876)) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13065927a)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be27c4b88f) (leaf 0xd95ab354))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 40 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(finish h)⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xdfdb836e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xb215429845) (leaf 0x140850)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x18ff182b0)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xf5de43c6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15e6b5294)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12263d272)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e25c43817) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x12a824)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x14be9028a)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11562326a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13a2344280d) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1005f925e)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x104a07) (leaf 0x1766e52a2)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12d6534a4)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ba2744681d) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 63 7 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 44 4 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 56 5 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 35 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xe5dc4250)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14267d284)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10fe18268)) (leaf 0x1b635469853)) (.fork (leaf 0x15226444885) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfadee3da)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14e86c)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x128e4a276)) (leaf 0x1c2364688a1)) (.fork (leaf 0x13a26c4981b) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xf15db256)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x153ea053e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x11c63126e)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a62cc49883) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x106605408)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x181efc2a8)) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x132e5e27c)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c23045089d) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xdc5b1360)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x133e6027c)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x107607262)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1558fa)) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xf1ddc3b6)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x148860)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11de34270)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13225449885) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xe6dc6250)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1438d6)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11161b268)) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222442809) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x16c6d129c)) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12964b494)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 18 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 47 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xe0dba24c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13a66d280)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10be10266)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x2b7)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf6de625a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14b8e6)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13a844)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x115197) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xecdd2254)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14d69328a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11662526c)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13e23c4380f) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x101dfc260)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x152874)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13d84a)) (leaf 0x1de39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 26 2 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(start h 3 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 20 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [67, 79, 7] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdedb624c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13666527e)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x109e0c264)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x188f0a612)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xf4de2258)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15aeae55a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11fe3846e)) (leaf 0x1c23746689d)) (.fork (leaf 0x13225c49887) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe95cb252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x148e8a288)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x113e2043e)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x13a24446885) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xfddf425e)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x150870)) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x12c651278)) (leaf 0x1d638c51863)) (.fork (leaf 0x1ba2744d88d) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 38 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 61 7 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 48 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 22 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xe3dc024e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10de14426)) (leaf 0x1e2384688c9)) (.fork (leaf 0x14e23c43883) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf8dea3d2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14d86a)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x126e46274)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x17627c4e89b) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xefdd8256)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x119e2c26e)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a626c4b893) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x105603262)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x17def42a6)) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x130e5a4b2)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 18 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xdd5b3364)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc214426849) (leaf 0x134e6227c)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x108e0a264)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x15687c)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xf3de0258)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1576a754c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11ee3646a)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xe7dc838e)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x146685286)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x112e1e26a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x13623c45883) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x16f6d729e)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12a64d498)) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 12 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 15 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xe1dbc24e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13be704de)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x10ce12422)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x2bf)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf7de83ce)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14c8e8)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x124e42482)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1b22844c819) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xee5d5254)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x14fe9828c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11862926c)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x340580a012223044010) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x103e00260)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17aeee2a4)) (leaf 0x12a24c42883))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12fe584ae)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e27c4d88f) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 14 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(start h 7 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 33 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 23 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [65, 66, 73, 74] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xdfdb824c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x13866927e)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x158900)) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf5de4258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x15deb4294)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x121e3c272)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xeb5cf252)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1458da)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x114e22442)) (leaf 0x1be35c69897)) (.fork (leaf 0x19a27446885) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xffdf825e)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x151872)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x12d653278)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 63 1 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 49 5 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xe55c3250)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x141e7c284)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10f617268)) (leaf 0x1ae35469853)) (.fork (leaf 0x15224444885) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfadee25c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1696cb29a)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x128649490)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1762744d893) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf0dda3b2)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xd219431825) (leaf 0x153ea028e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11be3026e)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x106605262)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1816fb2a8)) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13e8cc)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 15 2 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 34 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 18 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdcdb2362)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13466127c)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1328b4)) (leaf 0x1151cb)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x184f022aa)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12c828)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x156ea6290)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2644a885) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe75c738c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x145683286)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13583a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xfc5f125c)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14f86e)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x129e4c496)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1b62744d81b) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 37 6 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 60 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 15 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 21 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12781e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13b66f280)) (leaf 0x10e1f5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x10c611420)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x2bb)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf75e73cc)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x161ebc296)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x124641274)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b22644a889) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xed5d3254)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1468dc)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11762726c)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e23c4380f) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x102dfe260)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x179eec2a4)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12f65727a)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(start h 5 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 33 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdf5b724c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13766727e)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x10a60d264)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x14621441803) (leaf 0x18c7112ae)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xf55e3258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14a864)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x120e3a272)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4b893) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xea5cd252)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x149e8c288)) (leaf 0x10d1fb))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x114621440)) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2744888d) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfedf625e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1736df2a0)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12ce52278)) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744a88d) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 38 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 62 7 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 32 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 60 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 22 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x128820)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1428d4)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10e615428)) (leaf 0x1e238468891)) (.fork (leaf 0x13222443885) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12e8ac)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1686c929a)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x13b8c6)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x13e2744d81b) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf05d93b0)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x15369f28e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11ae2e26e)) (leaf 0x1f236464899)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x105e04262)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x154878)) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x13165b4b4)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844e899) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 18 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12689c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13f84e)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10960b264)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x188709610)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf45e1258)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x157ea854e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11f63746c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a25442815) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1298a2)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1448d8)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11361f43c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13a23445885) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x12f82e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1706d929e)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13c8c8)) (leaf 0x1d639c71863)) (.fork (leaf 0x1422744d81d) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 61 6 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xe2dbe24e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d613424)) (leaf 0x1e2384688cd)) (.fork (leaf 0x14e23c44887) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xf85e93d0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1656c3298)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x125e44274)) (leaf 0x116a2b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13783e)) (leaf 0x1c236464899)) (.fork (leaf 0x1a625449883) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1318b2)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1538f6)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1306594b0)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xe05b924c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1408d0)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2b3)) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15eeb6294)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x122e3e272)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12a8a4)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14c69128a)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x115623444)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1308b0)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x176ee62a2)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 1 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe5dc4386)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xb215424819) (leaf 0x142e7e284)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x110619268)) (leaf 0x1aa34c49853)) (.fork (leaf 0x19226444885) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14e8ec)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x128e4a492)) (leaf 0x1c236468861)) (.fork (leaf 0x1762744d88b) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xf15db3b4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1546a128e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1388c0)) (leaf 0x1be36c698cb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x106e06262)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x181efc5f6)) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13365f27c)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844e821) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 15 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 18 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c33c835d008619da645cc591916216a62cc84d18b2213a645cc8b191232144248837192e32443f587d30faa1f043da80870f5532466468c8b18fa32045998c8518f6212464b884b1066325440f880519221dc43c18c930f261e8c3db4c97907220dc36287da992b20e441b880d0d96203a649cc7d19022ccc63d8839106e201440387f30fea1f9c3e88c910ee21e0c3c987a30f661eac3d680b3079619e2648c7f50fe620e441b87690ed602d41e68678991732346458834991b209c62888289917322c6428c8910462094406880f191a1ed43ea8b31100a323e3f986c70fe92cc659887ea991b203c40687ab0d7e1eb2644cc8519121eea642cc8518f61e92642cc8516661e52642cc81190a1e12645cc7d1915320663e8c810ee531f663e8c7f0ebd31f663e8c4b18f21d243a5873f0e821cc438e87170d421c62645cc8b190232146448c7b1666202c59887eb10121fd43f987730f0a1e543d287bb0faa1ed43db87ab0f5a1e8c3c987830ee21da43b580b707a219e2598cc8918fa31fc6408c85166631ec6418b31190e1ee43a487d30ebe1fb43b987cf0f0a1ed43ca87a49913322463d87a6991332245998796991332146448786990b320464287769903320463f8760990331f4640874e98fb312c63e873298971cac625872c990f321c3ed4c8b991631ec5998c89190a31fc64087ef0fe21f6c64187d316621ee43d387970f0e1ddc3b0874d190f1cfc356874096631f6c3d586bd0f59320e3ed87c10d821f0a645cc8b190a322463d8b3318fe31f43eb87d90f821f0c64187610eee1e1c3cb87a70f721eec3d587a50f2a1e143b9875f16621ccc3a480890e7d2cc63958b310e59320e6408c7d0e9a1d3c3a0873317361cb2645cc8b18f62ccc6448c8518fe320463e8c790f7a1efc3d587a70f2e1e1c3ba87770ed21d843a6874f0e7e1cd400887170e39321663f8c850ec531fe3ab8c4d0eb1322e63d8c8b0f5131ee3cd8c570f39322e5998c8b0f312cce3c58c4f0f19322e6448c8b0f1132266448c850ef21dec3b487630eae2ccc3ac4c8b991632243be4c8b991631ec3b34c8b991631fc3aa4c8b9916320c39e4c8b9916321c3944c8b96562ca438a4c8998f632143b24c7b98fe31ec3a94c7f990631fc39d4c83990e320c3934c8796522c9c3894c8598f632043a84c7b98fe31ec39c4c7f990631fc3924c83964e2c943884c8198f631f439b4c7b98fe31ec3914c7f964a2c8c3874c7d98f631e43904c7b96462c843864c7996422c7c3854c7398e62b8263bcc7315bd31d656e8c738d162b6a633cc67134131c6633899e98df319c4ce4c6d98ce266a635cc67133131a64cb8c678d062652632c0090dce002a631c0090dca002a630c0090dc6002a62fc0050dc2001a62ec0050dbe001a62dc0050dba001a62cc0090d9e002a62bc0050d76001a62ac0010d6e000a629c0010d6a000a628c0010d66000a627c0010d62000a626c0010d5e000a625c0010d52000a624c68d0d0a1a6a623c68b0d061a62622c6850d1a1a5a621c6830d161a52620c5f9001530fe2fb800a987b17d40054c3b8be6002a61cc5f1001530de2f7800a986b17b40054c338bd6002a618c5e9001530be2f3800a985b17940054c2b8bc6002a614c5e10015309e2ee800a984b176c0054c238bb2002a610c5d70015307e2ea800a983b002c2e980089837002c2e880089833002c2e78008982f002c2e68008982b002c2e58008982716140034c118b06001a607c581000d30362bf8006981715f40034c098af6001a603c55d000d30162ad8006980715640034c018aae001a5ffc555000d2ff62a9800697f715440034bf98a9a001a5fbc54b000d2fd62a4800697e7151c0034bf1800e15140024bef800e150c0024bed800e15040024beb800e14fc0024be9800e14f40024be7800e14ec0024be58a4a000a5f1c52300052f86290800297bf11ec0014bdd88f2000a5edc47700052f6623a800297af104c0054bd58822002a5e9c40f00152f46206800a979f102c0054bcd8812002a5e5c40700152f261f78002978f0fb40014bc587d6000a5e1c37d000d2f061bd8006977f0de40034bbd86ee001a5ddc375000d2ee61b98006976f0dc40034bb586de001a5d9c36d000d2ec61b48002975f000c1b38000975b000c1b280009757000c1b180009753000c1b08000974f0d2c0014ba58692000a5d1c33500052e861998002973f0cc40014b9d865e000a5cdc32d00052e661958002972f0a640044b95852e00225c9c29500112e461498008971f0a140044b8d850600225c5c28100112e2613f8008970f09ec0044b8584f200225c1c25300092e06128800496ff093c0024b7d849a00125bdc24b00092de6124800496ef08c40024b75845e00125b9c22d00092dc6115800496df08a40024b6d844e00125b5c22300092da6110800496cf087c0024b65843a00125b1c21b00092d860028219000d2d7e0028217000d2d760028215000d2d6e0028213000d2d660028211000d2d5e103800096ab04ec0004b53827200025a8c0d500112d3e0698008969b03440044b4b818600025a4c0c100012d1e02c8004968b015c0024b4380aa00125a0c05300092cfe0288004967b01340004b3b8002012c0014b39800201240014b37805e000259ac02d00012cce01580009663005c0004b2f802a) (q (ReplayFast.packedGroup 6 0x1c1466487170d3a1c62646cc8d191233643fa87f319b62034363880e9c9b393433f8e4b0d0225c40cb896e9c9b25c4263896e9c9725c46ef896e9c9328d462d8a369c8f1a3c723867914ca09a45334e4794ce355c5324e45952e318454c4e439566319455a4e41960636fc5804e2b9c561a3a71fcaed0c662bba71ec14302b938ee1c18c449c7334041734e3781ea03bc3484e35934613744d24e3380f601f43484e31893a19f2717cc5f188938b606c867a9c572b8c6808ae49c53063433f4e1b80ca386a713c0ed01d21a42712c2a1188d388e33d815b19760acc0a38c429c432174072885e9c3f21bc21b88709c3b10cc3494df39be604d270dc0250129386618f86769c2f06540c981970cfa385631886709c27076c3484e1198fe324a701c679007a380a6e9c67b0286374a707c67b01b237ba706c9a309ce2692705c9b5136e075c0f086909c13050c65d4e019c0237ea703c6310ce9381601f8e0380e2367a700c6890de6147a6ffc465022219fa6fec66d0df619ca6fdc51b0d11377633c805f014602ea6efcddf1bb937e6156868e9bef14cc2e04df58d12080435282049be71a8c0994df1896a12e433f81430cf937be0af867a9bb303346ec8d451b83370404080969bdb16942e24deb8cf601746834de9868a11126f3c0a1014a310a6f2c0f101d6311a6f1c2eb0d1d37066db80950d7237026f0c67b0286057a6efc1a3096e19fa6eec4bb0cf9376e02280b89bb301dc02d809c9baf18bc3244dd5815635446214bfb8b8a2fec2e04dd381b232ea6e8c67706521bbc1904dcf9b2618726e6c5fd1891372e29785391b9307f43444dc781f6311a6e2c3e90cf1370e15482a51b5a186a6e0c06b188536fe329868f05b619fa6dec6330c8d36ee0ff86889b7302f433c4b418a6a083c3434b7d96d22df45a08c429b6f025c34f809a9b6b05bc33e4db38cfa2d0c59f816e9b63062c33f4d2b9a561a3a650c0db194136be134825f04ca17046d6c52f0d1136ae07080e50cee36a619e84449b4f18c425c86709b4b072c0fe4b4d969a311a6d1c5670abe31126d0c67907ca1bc41f14d9f817219e26cecc9b074e34a404a4d9b86021a3a6ccc67907ca1bd41f44d97860206f26cac2a505d5364e307860d189136462e085c30b22167c6224d5f8d1e0a946af4d8f87660efc3494d21884e34826c6c40107fa06fa6c5c68f055a0bba6c4c68f05f20b4c6c3c2ef0db60bb26c2c195037d357e34782571abd360e2bc8d81848e1a1a6bfc16d0cf935f634384db068214ac2784d6f9ade291a6bdcd6f148935b66b68aa49af335b45534d779ade29226bacd6f149535ce6b68aa89ae319e42c583c307c535be5208c5d148535b65508c63154535ae33e819d02d934be22b8d2e9a7b34f452f4d699a7a29726b3cd3d14c1359669e8a629ac7056c33d4d618cf20f7c1f18bf9176631126afc2d105d53576630827c9ab712b433f4d5982e619f26abc5970d1e099c3444d558cf60ab40ad4d538a7214cc0f686869aa30f14056867e9a9f1a041fb84d09a9b0b9c3474d4b85a60baa6a4c1eb0d0d351e11f82391885351611e82351885350e176868e9a830ba43474d3f886e03dc33e4d3d94b2317c52d4d0988be342269dc19d038934e634080cd03792e465c88b95026934de30e861b185230cc6244d358cee01a407080129a67168c6224d318b1a16546224bd98ce219bc5ec8be50d2534be2298c489a5b1a3c5b48d2b85560b9a693cc610bfe349a607c66b181e19c2694c01f068619da693c4e50bbd34961a783e8980b30146224d238b323112690c4351891347e1cc849c9a3b0c9c33b4d1b8b32162c2e34d1980ca056a68bc26705cd345603480949a27107420a8c489a2304d4687c10b1a1b043c6234d0b8aea15cc2b68095004a1a1a684c465021a31246318c469a0f057433d4d058d0203242684d0389a21a02680c2b50cf533fe58e8b2c98ab315450d4cfd98aa286267dcc55142d33e662a8a1499ef31545094b319662237267acb3111b533ce59888d899e32cc446b4cef96622352676cb3111a5322e645886c98b3316442c4ceb98b2215a674cc5910a9339e62c885299cb31644284c8d991a20ca671cc8d10613386646882e99bf32344164cdd991a20aa644cc891041336e644881e990b32144014cd9990a2002640cc810f99335e64087ca993b32743d84cd5993a1eba63dcc7b0f41334e63d879e96672ccc3c84cd196661e3a63ecc7d0f01324e649876e999f324c3b64c7f98fe1d72666cc7f0eb5312e62587309997312c3974c7998f21c7a664cc790e39331e58f8708998b1a3432a4cc38d1a1892660c6850a0932fe34284ec997b1a342444cbb82c219ea65cc4d50d0132de0b8867c996b14cc30e4cb3884a10bc6244cb18c62190a657c1bf0d0132b634286770d12074c2754cab889632a6215843b1891329e343852f0a721a240e581e6994b14bc301861a99470364650c13f025d327e33d806502b931565078c5514212cc64678c5311a13226642880719122cc264cc083010a19f4621839f18b63112642cc81190a3262644cc8519121f52640cc9d19021eca642cc81190a1eda64ec7ab0f5a326e0338679071e01b433b4c998fa21f9c3f48c830f9532066408c7b0f4532066408b330f25320663e8c810f0531f66498c7d0ee1324e3b4876b1923) (ReplayFast.packedGroup 6 0x3b464a88ece9d8b3b147684ec9929a3b42668ccd11d913b16668894e9d5b24dc7564e47926a3ab2757c9331d5d3a764988eae9d6324bc7584e9b925a3ac276ac92b1da93b5e4948ed49adb35b476b4ed3924a3b5a668ccd11da535b64938cd199a224226bcc90d19a333444784d7399a223d2598c8cb16613b064668b3099eb232467a4ebf918e33d2679c8c519e53a5e4618cf299e323046784cef917e33c2721ce4319dd3b7645d8cee99a3334476e4e43917a334666888a29d7b229c668ccd111113a564468cd199a221ca715c87719a333444304ce799a22192675c84319d533a64208ce89d773aec6734ce5907a339a668ccd119c93aee668883e99c720746714e8d9036338a670c81919c1337e40b8ce09c7f38fc66f4cdd9026337a668ccd119b938fe40a8cd199a21fda643ccd10ff532066408c8699af335c6434cd199a21f7275cc7e119a333443e24e1199a21f22625cc4b1c213b7e76f8e1099ff2c6c67f4ccb8e0a332a745c707199531ce6398e8a98ef31dc75c4c7598ea38fa639cc731d1931de63b8eba98eb31d47154e999d323a52761cec31d7939167228e429d333a6474b4ec39d863afa722ce451d813a6674c8d729d873b0c6bc4e459c8a35b274cca951d313b0e5498ec29c8b2a447224e9f9d3e3a6a750cea11d3939267248e469d8f3b1c7624e9f9d3e3592750cea11acd39267248d3c9d8f3b1c6b44e9f9d3e295a750cea114a939267248a529d8f3b1c5284e9f9d3e35d2750cea11aed39267248d6e9d8f3b1c6bd4e9f94663a7a750ca311d4139265178e489d8f28b47634c69930231a2753cea71d213aa67548ea29d573aac7524ecf9d9e3b2a768ced11c993b26764894b1d993b4e4918ed296632cc47494cf599ea3aca679ccf31d6933c66788ed899df33bc76d4edd9dba22e46764ce59076339266ec81119b931f663e8c9c99a3334466a4c7d98fa31ea668ccd119a531f663e8b3299a333443bf8ccf0e863332665cccb198e1c6a7a9cd010d1d3d4658c8b1b19fd3a1e2c48e869b23346c6c84e5f832a397a73cc3451cf136ae06c8daa9b2f365c3404ca78a66329a7a7c4d50d013d360c7867e9e97062433f4f49896219fa629cc5308f93d1e26b86809e8b134c3404c5198a20fc27a1c4a70cfd3d06254867e9e7f12ac33f4f3d84061a2279dc1e90d0d3ce61f286789e6f126433e4f35895e19fa799c4970cf93cc6250867c9e5f127c33e4f2d893619f2795c3e10cf13136626834c9e5314743444f2798be161a792cc5706fd326603c8c989e4731741194f2189ea1a1a78fcc610bbd3c761908676989f313c0274f1b83861a0278cc1c10d013c5e0de86809e2b06fc3404f1385de1a3a788c3e30cf13c3e1ef86789e1b0f9c33c4f0b865219da784c3250ced3c1e05d86789e0b08043444f0398b60892780c0130ced3bfe627836a9dfb13cc3434e5d89e21a1a61fcc3f1cb9342608a8d089df70524240867c9df319fc5e78bd1095d3bde070812e9deb04fc2224ef38a321a22778c069003a0252777c3010c5a190a776cb991742112a775c61b0c3a18046c94ee980ee02046214ee798b6153a772c6110c261a4a771c5330c3539766168e5c97e70f7c6e28bf31816398a770cc4d09fa0d32625cc4b0e8d3b7e62587449dbb237c4704edb91be238a76cc8df11c93b5e49c893c9dab24e449f4ed3927224ea768c96112c93b3e4b089669d9b25844b14e4d9c9a25d2765ce4d12ed3b2672689729c93392451d4ec79c9228e2723ce4714d53b167238a689c8b391454d4ec39c8a2a72760caab15593afe5558aae9c87390c55b4ebd9c862ae2715ce2b15cd3aee7158ae89c7f38fc5784eb99c7e2bca720ce4116093ade7208b069d6b237c4734eb391be23a2758c93912813abe49c89429d5b24e44a24eab92c225a2754c96112d53a9e4b0896c9d4b39344bc4ea39c9a25ea750ce4914793a7e7248a3e9d3b391c5364e9b9c8e29ba74cce45153d3a5e5558ab09d2b390c55d4e9391be23aa748ce4d12f93a3e7208b0898b331644354e8d9c562baa745ce3f15e9322e64588849d130c3c18486929d0f19dc2c784db0a2a311418f86eb06493a16012802709e13a0e02282a5025d3a066f3818a9cff340415686409cfb19ec0ad8d551a02190273dc67b193e01940b1809a9cf30d041a3867700c6025273bc4471796111273ac6310c8d39ce33d8c9b070e336c0ad4e719a42312420b84489cdf30b46244e6d9b420f8c33b8c911ca139ae64883591ca219da734c06f1885399e6f88dee9ccb0adc1664e6397823112730c1930381397e0c981970cfa18c43374e5d979e312272dcbb9177a356a72cc0c71caf019404a4e558a5e1a2401f8e509ca72dfc6214e518a5e372c0e586889c9f0eec1e18c449c9710846934c898296322266dc0e10ced322606b8dee99930c8c33b4c79833e133433e4c978cfa31246908483093d323620f8d6298ff07bc0f9869099270ff420081bc9bbb19e46ee80bb0152310a64ac143029e19f43188d21093d321e64387e29917322c62ccc59192a320464e8c7b166631f46498c7f18961d1439f8c8d108a20dc66b808d0f81325664a8c85191a211464b87e2992b32344238ce3108a325440d4c87990e320c66b87e4990f321c625874518fe324c63e8b3318f6327464187c69897312c63c8cc70e0e))) (q (ReplayFast.packedGroup 6 0xf1c6ea8c5b188a406e2b08fb8a03305240a18f40a01b364c20b900ca02f05240a18d5aa01b30fc22e900ca02b30fc225501386a63bfa808c4290895403e03e807b18fe3ba2806c44b20170cec19c8ee4a0132e3462350078cf2311472783851b89347e2428d1ea00b15b46fb500381361aac04e5001810208e404d4fff8ac2190c60185c69fc319fc0a18fe11bc13ff632e85c69ff701a40708cba9ff30d6c7864ff79c9e19fc6228143077a36c27fac3c7077a31127f9c0190d213fc622686ed088d34d633b801d0396010469a4fef821638a27f6c6770cf23fb41a783530d253fb633b8679070a3c345df8f0a9faf0ec47eb4feb99de23da7f4cf37177a3cba7f3c679070a0d3c7864fe59e361b4c78b4fe39db23d627f0c1171c51343633f867b1bde38a406b80e31a1932f633f867b029e32f27efc3b507821a4a7eec3390d253f6e4d181cd13493f664508111113d3f5e1dc86929fab14dc30d4fd380d219da7e8cc11188938762168e1c9f9f10b42198d8e9f9b3a445448a251d8d3f2e25a8df10cfe068c65b4d5d839235727e4c46508be31227e3c0e50cf53f1660f86409f87071c7814fc18ae636ba7cec4451cee3e727dfc67b00ca39f27decd231f3d3eee33c8359070e3c3a7dccd230b8d3ede09a81811bdd3ed633d867d05b2050c6f08cbb05620acc6f28d59196e3ece59f8b7718853ec633c8e4f1b893ebe0498d629f4727944f18fa309f61a4a7d6c87101e621ba691c59f1a453eae69f8dc69f53105c2108d929f4f34046a64da58d1201046d24fa58fea029c3f94fa393ca14044f14fa1936e077c4da4b8d9b6a2e346ac4f9f8b8e1c042e14da59b4a1a227cecc271b253e6e20c84231b253e1e7c3861e980b2ee46024f99854e35327cbcbd11e6d3e5633b8cc90de63c2a718c6311c613e4e69084469ee732447b94f918d0e0cfc7c7c4db1cb93e360a28cba9f1705146f74f898c6219f271dc38b1c75314e6c986209ef717ec6244f8394e23e0c5394c7d9892364c31686709f0716b47c14d7396ee3562669c33d08893276148828b188d3aee5648615158d312e7158c4b19be33a44338ebb19ca223c6738cef193a33ac434887d112a31646718883112e2cc44588ebf19a635cc4568e97120223f463e89171226243c69e8eaf1d623b546bb8d671aca3b446678d7518d631b44d889af135a27144e089bd13b6275c4e98ea513e627bc7bd4bd797a60c3c5eb83091d123b946294f878e06187271bc52d0d11389e7138e37188d3e1669b86469f0716ac6224f81872631127bec9e509fe278a663c9c71386331c7be4f7f8c5a191a7bec9db13ae27c44f68f7b9d463a445138a251eae3b1c5448e4c9ef304146234f7785ae3dd625a867e9ee711b40974f7186ae1a4a67bccf714413dbe4e889ea9edb27444f34ed3935226e2668ccd1137d31a64d489be9d8b3b146344ec99d9231a276ac90b1da935e66bc8ed29ed7242c7694e439c8623ca76ecedd11e531f672188f89d2b3a544524f5b9116229271fce951155339e44588aa9ad3218c43a4ce590c621ea66eccdd19c935be6b78cd199a235a4762cec51adb35b46bccd791ae735cc721ce431d7b3af474ace951c5738ac6738ebb9d76321c71f4e619cc21a02625cc4b1eb53b7e76f8c7c99af3b7c66b4c819dbe32027b4cedf1eb535be76f8d6e99a33b7c6684d699dbe35a2762cedf1d8935b676f8d6c9af33b7c6bc4d739dbe35ca721cedf1c853af676f8ebc9d2b3b7c74a4e2b9dbe38aa673cedf19cd3aee76f8eba9c7f3b7c71f4e119dbe384275ccedf1d71321e76f8c869ecf16bc2834f658b5e0e8a7b1c61709dd3d8630b86089ebf0b740584f5d8cb2195a642c659091532066408c849eb732043fe4cd799ae3d6a708ce110ff13ae675c87f898fb31f43fc4f5b98fa1ffa643cc7d190d3b367668b129d1f3a3c5884f599d9a2c42639cad118e53b665678c729d333a645624e4d9c9a2b1274fce9f1db13b2e7658ed89eaf3a7c53f4f559d9629fa62ac9f718a93a964fb8ea4998f27d47524ccd9396277a667c9c913bd3a9e4e589e098cf319c4d94d779aee26ca756cead1d4d391e7238ea69a7b3ab469e4b339c8e34f2669c905123531ee481891a99ab241448e4e8d92062472598c8b516613b0645a8ec09917322c44e4ce39916226a66cccd919c532166428e8c993b33647464e119c221f7a63ecc7d0fbd3ae663e8eb899db2c5458b4ccb8e2e332a76dc71919953a2e38b8e8a9d671c647454ec39d862b0a722ce4515813a867508eb29db33a845404ec79d4229ea724ce491d8d3ad67248a769d67392453e4ec79d8e29e2749cec714e931f663e87c6990331f46404e1198fa3842747caff1d1d3b3657e8e8e9d6f2bec75b4e4195f23902639cad918e531de56b8c7698eb2b5463a4e99951e3a62726ca8d1d313a7e5158e9e9d9728a474f4c55941a3152752ca0b18a933f65048cfc9d47281c67e4cfb940a33ea748ca0319f533e65008cf89af727fc67c4cf793fa33da6b7cd6f1375334666889aa9adf33444d34c679326319a6bbc99118cd31c64c78c709aeb26346384c6f931631ba635c98918dd31b64c38c6c9ad335a46354c69930631aa668ccd118d135a666889849d4f257c7534d3d92ba3a9a754c95b1d51359e4ac8ea89d57255c7554d6592aa3aaa767c9531d9d) (q (ReplayFast.packedGroup 6 0x3d2273dcf171e3639ec6cd868f0bfa180488081930cfa34846588d831a2944063698d9b22012cd672a8686a20331e4301868904ca0aa4032846b008a421479f8dbf1a8234047c44e7b9e363c5c34782a90602419433b8e7b032619f431891010c8e1a246808265008a2d566a0817b026539ee78d8f170da61a3c15490650cee0c0c1808c7900ca39ec13280451d06376c0999085017e038c0728b55166a44145a48b2f183e1902597c67f055234245978c351e7d3d7e801809d0d0e34a42998e5c98ff0d0472e4b2f8cfe34248188dbf0ca235046808dd70c8a40dc316865d1892172481985331b963b9c0e6868696932d246c1856d013602543438b45165e008c7f982091b923c140d28c7f034e3d7c05751058cfe17ec38185ff0a2e144c8188dbf0ca2350468091030b92197432251038cee360c2b08095206e34a470c4e7b9e363c5c347830100ca0aa483286770d1243fc73d910102c619dc87f8cbb1a0e039468082b31cfe191c7748d830ac241843168c5f012a40dc69490f49cf73c5c78d86d30d1e0aa483286770d1217fc38185fb13f22b4c75d8cff19da0c0457b8b0d1eb23b6455e897f1cf64402625c25904c63ba287fd00321fe026a73dc67706060c0436980651cf6312a880c5ff0bf640f433e4c4b80ca3c1c5a48c790332312a73dc25904c60b8c7748e7b200643fe2ba8d7c9897425433b8e0d128e19fc84d9053150601946258d7d0b92400c80081631a0e340415986451bba19748184c4b80ca367c01a8039120e203c33b8e21116e221c41b8d830ada158404d8e7b0d0e273c040808305620acc70587c3218241846ee87f5214e312a87ec045210943ee6df8d40a1f314cc8788cb4a1ef293c6c18a4c9f1319043238d830c5a025469484451cee308c7c28c491b2616d461a866c9d0b427468082e30c923a147c450f58cee17ec2ff8f95062631226edc2651bb542e66cf8f07008a2e0434489f913c638344d690b8a1e71c0c7c390f18cc61722877ccbb02ea04d2876c5270b4a172284fc28f213d43ae2e286ff0b8d43a67878bb31e21439e33c83591b423c3c6089036a1cb105c6c950e380823bda870cba50d25437e69a8688a1bb0a1c1664f8b81ae3e2a7f7c67f02a23fba7abc9c713b63a948298a83138642e44eb89e513c627cc0fc8ea3188e289c7d08f56a1b7171432f8620a1b301d462150b9950642e286bc10f1c51435608d88b6a17b0a8c85e50d3936e1b5c4da501387f6404a868c9a303a62692867ce4f1e55433603480e11ac53f4e69483411fa60252865c19d1e293f360c98f149eaf26f47ab89d31c9a27bc7e64c999ed21fd43f983c7193143263648190a18f1fd41e287f29fd73b444548feb1dad4316438906310dd430e476814911dd3fae7f5890ea1832284684889ea17f29c4539902d84e209bc62150bba0a6426c54189c713b63a9485d902d216f279485b89e2a17b0a3415780e31ab942ee541909b2173414c66350b783f2311a85ac7c101061f0a64cc7db19ae32643e050b3921e3b5a627c023189d42c64f286d913c542be2d383f30b8942b61468c46a0b3184c30883f320b142ae69185c499331f6c66b8f690f861fcc6a88c98a15319b430c85c8a14f3a2c18a8ccaa14b19ec06e8d629a93268c27089a49e773cec36a8d48a147348c6d185c8a14327944f181fb03e21a4284fc289188d427633d80d91ac5426e50f8539143930a63368c290cdd426615d8db4a12f13a478f509590e232a44375093833a19f2848c9b703ba26d2655cd291955423e29c85331b921a1a846cef10d0d422e7688a2518da3a444d689ef137a274a64cc3991931422674583171995421e0a48f34a10b367c36380bea107105c2108d930c3d41be487906ea103310c0a68d06a0ff169c628507d868234a434382450129313e1068c4e9fe7008c7f9507b993a1a1a83ccee9013941de4f281f913c541d604a8d291f3941ce774809aa0e31f041cc87c29ad73ba46b5506f9dae3b42836c67d1dd236d415f8c42a0bf0f1c82f506b812a351c3434deb828e37aa68fcd1f0cf941a633e90678c62191a832c03d1ded418e6548c651f55408e811873ea0c3360c2b4809b188a317c774501ba06e0e3480d50099dd2402282fcdd5077a3174622505d97363cca82dc5290c3941661fd8692a0af137c7735055804a351c04a505394e216a4539505188363f4c646504f9a261132826c0851885412e33c8c9b00d23c3c1ac8676a09334bc8198c48a08f191c22686351a2541166978f3ea087348431a8f2ea08318b43244e2f873e38bc621503f9b06190281ecd211fe140ee4f281f513c540e611f8fc2a06f0e141c68c449fbb105c5e7845d08b63f7422550338cfe393c8198c44a06b1a248078dc90daa36ea819c4871e9137461898dd0a063356c79f8bd518f934567f884470cee34a468a50278776409c727502fa04e3112816c9c313ae27cc7518a271eae39345448ec7144a3a444f689ef13ca278c4e981f5137a310c4db81e3136930166088c04a05729c4539826b04da310a814c52f1a161702742c6790cf603640328e031b3e32ec33b804502c61a24801809b013a1a1c6c1852d09b63a12813cd230c5e19ba812c52b0ada1702625c7db149a025462590239a521d02810c5631bad37263448f051b92071c807501f8ac215a4727501d877a) (ReplayFast.packedGroup 6 0x3c1e33185c29f3301942fd85ff1b913d663478b6704d243d483286771eb23e64344859300ca3c1c685868f1afa43fc70d8b451a8e2e0c73f8d409eb31a3c18080651eb218c465886471b063d4c04a903f1a5211127acc68f16ce09a403290f50cfa3d6434480451bb6421405f813307b23a0c6a08dbf030e19fc8148f1b218712d426c502998f2405c6834e839eb21a243478e8300ca05548148c8d1cfd3d6633e90f520ca19dc5b3806515a61a3c17c8ebb06022bdc5868cff19da3d6476c830304d2164c87f8f0700ee430c81f8d41170611141a1834120d538863178642a18719f486188b7110e388462c85ff0bf642544408897106e408c2c9880f190233ac434887d112622cc75f88ff0fb6019433b90ff01061f0c66b8cdf19d2219c43c888f115e3a5c47d891919c62cc466a89211d3a3ab404082691e0e383487b909b21ea2af468082b105663ba46f38ddd0cfe251c3fa90c11ace3b7c4548c6719ba33bc6b488f71eb6245476e8e9b1222359476b8c711da226c463789af138e3a9c81089cf217231b44bf84b51f1140862ff850d0a2219dc1a0856d204213dc3228e87185e43826fcc5731cfd411e690904696cf2d9c6fc867d1cf604fc87a9039165e1a3c6a68d3b1f821a2420285fb0bfe32bc6908f37088d2cbe73d813f21ea40e4032868f1a9a34ec12c82630d1217ec2ff90791f8e358a5b3cdf90cfa1a3c1568d010c62191a72ac1471ca92d062fd8e6f1f0d37e60328df9168236ac6b14df9968237e47a985730c8137266f48e3b18912d060328e7b027e2d046e48d2916ce37e42228fc71ac52d9e73d8065168237246948b671dea3f1c6b14dc9812a02745b18dc896cf3d4c5b386411b06026c6e4cee904b21a3a5a0d03921ea2d046fc8d4c968340e473d806521ea35347c2c13f028204f487a8f531bd219046c1809b012a34a477a8c231f0a1c0c29986890d0e01145a08dc89d0b3a142254b499b7e3c4a882c9a3039e2692740ce810cfd3cde1d28f369d0b2f4c7ca4d3b8d1e09946a6508798f2064c33f8453210e341a72ac0771b6937a67a98e771a5202546c18bd98592190271dc2ad1a0239fc3238d831862345281cce7b027e40e287ecf630c52330a59ac0df1abb0a446ae50f396fe36ea59ec0711ac540e681c8b3d21ea1a3c18083030ae6190c879868904ca2cd433b833d088a3f1c0328d62a1e318648785039967a1a3c2b98e7ea1f3072c7804f8d81ae3e3259ec68f060239ec59e830300ca43d473f8643196243cc87c867d0d121a1c1329003207243f26ddcdbb0daa3c1287ec689027a050487e50f9860643e26d7d03520052cf6347830100ca39ec87a8d831a1615b404d80950d0e34a459e84451cee3f1c6118d931ac63e1c30e8d0105c604f434485390c8e01143188dc90cf92ed67848bb51c3143f60229034a02b39746a386870a660d0480a861c9cbb1a2404d80951dd2423c6948fc31e06074472e4e7b9cf643f434790f50ae63c5c73f868f1a9a10146d750f585521a3a79bc67d18f218c479b50fd9cf61a3c18083030ae643f478d84050b8e190c33384d8a1fb39ec34782a906060be487e86030d12099459a86770c0217f42b98c791dde312487a833d1c7543d62b9868f055236fc73f8d409c77180c3448b350cee10642b990a90b3e169c2cc85a51c7643d4648835900ca367a59ac57300e200fc6cf83f9200a2cd42e04bc38c92198c30e50f58cee3c2c5eb84030a6e3bfa87ed0fd0d1e0c0473d83030ae60be47cc86890e0617042e4840507ea100c78d8eef21ea32c433e50f598f21a3c154906501b204bc6488f990d12064c2cf86770b3238ec2ff8573067a4384321865d0cee3e5470c84e31a4643d45df830d060e2f0c3168bd91e8543f673d90fd0c0a180c2fe868f0d120c0c13285731dde344c2228de9067a1a1c33b8071007e39546cf83f90b8143f673d868f05520c0483286770ae60cf47e28eef088a43867e384171d0631242fd8688979f2f3c5e98bd108523c2c8708f429df33cfc5e08f349f231a1c2958f909f7f01946854e7b8d1e39ec0328d0b01b23efa646cd8301293e6606c8e82a0f311342228d211a5241e433e503f9f8e358a880c1491a0d39ee73d80650d1e440415486030bfa18043448265207e3e641568d011cfe191c6c180951a2a34a46188d13088940fe0d98301207e39fc7778cb10c8632346a08c490c6611346df8ca9196e19f47e581431df140fe6c1856d012a1a1c694801d088a106c33b4c4b98963532880c68f00ca0aa483286772202307c611903f08894406032868f1cf644040e290fd0552419433b8d3b207a19f287ecc79186630e461a85fb1c2e43f269dce7b0d1e44040e28c790552419433b80651a763a141568d011f11440603282f906020c0c88084cf1be240a404a8d830c86199c2e350299a5240a4222510189b23e241fe8ddb0d123e1c7ce8d29012a360c8798642a07f34a483e903f01293a166a6826504b2098c34490ef9dd243fa87ecf3f0d12099487e50299f8e32ea73dce7b1e363c5c032868f0602342c8148193196219f2814c68f205239ec78d8c790cfe180c344826500ca11ac06c8045210a3d2477d8cbaa05339ec0328f170d1e0c0c68582a906023c6c63c80d91d061a2481485ff21de036409a867f01b2019484e8cbb1d0a0ac477d83cf1a12)))) (q (q (ReplayFast.packedGroup 6 0x3f0a896d05f03263d32895c56d1b061a1c0128096a2533b94317866aa24f3b9434985a50cd5432e17c90caa24b0c0465851238a5e186a639c52f0c3538de71b861a979f0a943444cd59a521112794cdfb1e5217fc2fd831b19a939167228aca97972f2c5e7508f8a5e423a736ce6d0cf13b0e7618c7298b3316444c502998b2225a640cc8120514486134868ea23f032433c83ff019e1a0280dc385203541862b09060968317fc5a04fb585ae3ed27e5c4b91f952fce5f986789a33346433d4d859b0a1a02880cf5322013e667cc86789f1b3e3433d4fd3868a3f4a7c5cf8b0cf5412e032904a9913322433d507d867a41f27fdcffb0cf53efe7a98fbe966b0a7c59a4f739f8e3dca844d0890ced44765bd8f12a2372e54789508b8c62192a884c67f032a0b4c7144f7b8bfe3dea835c52f0c3617fc6c98f86a21f274c4ea910f139d33a67b48cdf19d241ac33e8921216a3a6c76f8d6519ba31ac6729109135e22a44e08cef13ae23dc4f9890f1d463b5c8458e9ea2332ff43234d338b3a34ca88bc0db0ced38d68688e350d1144561fe85930b81444e6118c211c31444633c83f91e1d2d1675a8a8a96df23b477d88eea17319f40a190b896cb025404e8b6516de2d12887c9cd21a63b4a7cbc67d0c623e5c718510d99fa3a7c5128e9119f642c44f4510b81ba039c2264e319c6219f2702ce050cf1322e7a98c8a968b2d146215109911e22444438fad1ad1441e6138bcb18913cde09f8f169f833ba46a38096965f34a404b4dd58fea1fcc8638dd50cfd40e63fa8d510fe539ee7618acc985f1f0403c87c29d0f33a48354f89818e033c78850b99dd236d26eec8a108b2227a74fca271d3e3b1c6ee4fbb8cf20fe47dd502187123112637c14d19753f6e2b08569188932fe3438689039a32fa867c679206e433a868d0d11fb619da633c061188537765448e4c9e6319f479886fb1e59379e1528d4ca1373eac4374e37854a38da87bc25d054a419266acd210891408e64d8fc71ac533ae2bb86409c4b0a6c7124e839e1e3a0c6e24b319a623c426b7cd710cf240dc80385911e1d3f4678890e91fa13d5e00e8ee9013d3efe16386409b8300746e04c99812a34a42224b3d8cf6038459e4d499a92326271dce3b1f7e3d5a663cfbf1c76331a85dcfbf1c7642ea750ce3b1d41392671d8e489d2738ec7494df99bf235246b74d6d9bf235246b64ebd9a9237e475e4e2b9bf235247154ce399c62cc2760cce31d813b7e6a48ede99af352466b4e119a92384275ccd491d71321e6a48c869c7f35246fc8e3e99cb37e46724c81990233aa7b4cd491ed13b2e71d8eca99a337e46a48cd09d3f38ec74f4e999f7e3a626b4cdf91ad139367df8e4c9d873efc7614e459f7e39127aace3b1ea93b1e71d8ec69d6b38ec75a4e959a9237e474a4d799bf235246bc4ec59a9237e47624e439a9237e4721506b9bf2219a814cdf910d1316662c8882967b2cf433d4d7d8ada35f2741cbb91816311281fcc9b1ac5386e31982c10c853f462e08bfb0b8a15a47e84d019a0236fc6a14ee19a463114328866e9e4b3c947708c44a02b18cc3188d7e98ff1a1c26d8c7ea2070aa430f50ff8cf2393c79c4ca180823282832d0650d1d41d622a84510d253e6601f82651b3d380670084fd09f21a4a87dcb4b1fe53726318866aa10f19ec1568dee9df338747964c0999220d7c0974d13839e13743434f79820e3de266cc1db1e45323e8588f6c9917326c84e4efb829e3bec33f4ce398b2338c4438c8b10de1b444384c819a923204407880d191e3362858c9f9216227ea71dca4d0aea293a7dfcabf21ea2af262ccc591bf321747e3885e9a931d046a48687068e1cfa6a4c74100521cfa645c881191533667b48cd89fb73f6c6a48686a1c33d6434786030d1243d48708d3b1bf23d6434786030d1243d48708d3b0c0217f47df50e19eb218042fe8b6718f21a3c17c90e104d243d471d8d130ae632c433e81930cfe34bc73f86411a822fd46df8c091df23112604cc09181640c259ac2b11669344e03290f51eb22d9c347826918f20be430085fd21c231246898d0b1cfe32c46a0867d1b7e421a689cf5916ce180463c868f05f243842fe8d1300ca312413490f51b9211346a08d211b7e421c33e4e3b8b3e18bc71d866f1ea643ea870cc1b0c1e18b46e785b30cd54126824867e9c7715846eb4fbf80ca3efc6e44f85867a106c2225065855a35327acc68f1eb215cc6d580651cf943067ec90c10cfd3d6687a8b671eb2419434782691a9a3efe7df8e7ea0cb3d6487a8b670d1e09a471c8d4d055a41943188646a0cb41943478b6721ea3d641348d4d055a01947c2867ca0cb1a3c5b390f51eb209a46a6806520ca19dc73f8e3b1b0602546948445184643827acc06516ce1a3c1808f59027e3e643188cb10c8e16ec6c190750c393e663478f59027e050409e8b6704d2019487a867d1f3235046df90ff0d1201146ed80bf1706440a72ecf070c39440e1ed83dd00ca1a24022908521ea358c64f8deb1f8e03840a19017203219dc33f84c52206397480a8d4718421a1c1a08e18a20719dc2c585bb22061874610900ca1ff2d9c34782691f323d6403285931b3e04846b14f998cfa1a3c1808f59027e050409e8b6700ca0c0c13490f51a020acc7cc8689008a376c6d783d90d0e15b42998cb50c8a) (q (ReplayFast.packedGroup 6 0x464e25c91929b4f30cc61a8da69d03307c32351938cfa019425a8df10cfe327c8c982b305be3a028fdc5330c3947e6299861ca3ef3f043434f81872a3e02846cd810ada42328facccd19d147ce33d8f1b1a0e31e477d8e30a3e33ef434451ab8cfe251c8da8ed1235547be0638f1aa3db359c6ba51d7a3ae3b428f5d1d31dad472e76f91caa3d33dfc62451e78ada192a8f2cfc3188546fe725910498db3b747688f6b18da3b248df51e3a35a243a8f0c67b01c60ac46b151df9a16323422251dda0d61a225b6c31d063611225bcc9f916f22db287cc01d21f1395672a867c9dfb15bc6fb51058d1227ec8508e9e9c4f27944f1907703f607c47134cdf99be4412790cf210dde3bf28edd03b1d3d35a614e8d6897672ecc5db8f48a3b336042b68f3a96db278c74f4e819bbe12d47408d7316ba020407e90b916da02627c7cf8f0ced35a65c981309f1f00946948f8f0d0d46c68d88d68a3af3b5c8eac8a923a733bc4874e2f8f821f0c0428e2e9bf737ec34451d18c6219ba86bc2d721ad473e66b8cdf220a21e444788a919ce22846b484a519ba1fd476f51cd9a4643aa717c7c10f8641c46178e2e9a6742fc62b8d32a39733748e551c9a3923b228e5cec91ad247268878f6a99c3441466f8ce1101e471e8638ede98ff31fc33b4e919d2246728e2ccdd1ad1329e0108ca69cdf30cc73751c39d5631aa76dc8a1021a227a8d5cf5b18da3b748d58f6b13863b2476d4ceb99d61a1a8e0cc6d237f46ac8dec9c3237146ee8d68cf11fb23d6a76dc9dd23713ace33b8eb31db600340078690a37331a44ec8e35221b27cc62a910ca36f31846234d7b9af646a28d0cd6518d731ac8d051b591423f2444f4cef99de46b28d9cd651da231ee6358c6d234231ea8d8cedf19b946be63691aa98f746ac74f4fa59f4a1fca674cce719de46b44878ed71d5631ac8d08e9f235631b4743ced11d9e251c7b58fd9221f3d6c76e4feb93ca3a7a6fdc5890b9230346fd4b6f96de3faa71ace35221d44168828e86a2e72dbc8828e3522e633a271dd1731c7537e65b791051c6a37e26b6cb6f220a35b275ed1051d7938ae8828e2a9c7f441471f4cf7a2e633da66ed10519b93b4e71a8ed29d9745cc7654cd196de44146684c699c6a31a27aad1731ea93a568828e949af344145b78d789d8b2dbc8828ec49aef38d46bb4e43a20a2dbc7214edd96de3b72760cec116de31ea746cb6f1d823a328d6cb6f11ed46ae71a89aca35345cc5114c5998b222c2640cc8110fd469e62c88b2a34b2dbc47d51a396de23fa8d0ce35135d467e71a89b0a33b45cc512519ba2e6289a8cccc8110f9465e5698fe2a307275c4de89f3230545ee30d8e771682111a7d2c7f51f4a45ea687c4b51a1e19fa8b0c4c10c7219ba734c05d1cd1331e211841918913a7e8b989c7138627744f88ea318aa3a7c6638a25227a45826c1d11f1b0546560a191938cf6019465d51918ada19028c7cddf1e8946360a18c9e9b9b18046e64d739ae632da8c5c56d0c8146266948098a30f2a0c829910ca30b06ec7ac509ba13621c28c1c9d3221b45cc886502987fa1362671c681027e3c6a886c9ef221943466948ef49e773cec3434ec198b23b04868867f19c6377445b50d198b23f647604c599902316443e90d10cfa40a4706cfad110d43466408c591c3e21f25b7cb6f0cf538d671a868721a238343444ec191623b028c0cc1d182e34842274c819902441641c911f106d383670691050ced45fe62e8e4ea2fb15b43204d3394e234cc539517b879219fa8bccfd91151434e4e389db13ba273486989c0a2ef244c74d4de79bce1a3a8bac67b0286383a8b9ca1f0a7228728b4d1690cf545c60a08daea2df0bcc13b516da2ca19da8b5d0f5169145a68b4868ea08b19f44f289e320ee07c40fd8c471c662e32614c67f1852409c8225169a2d216fc73f852f22721a228b4c3030d1d459e1ad8bcea2cb106c6694fc385663f0a852c67b00d242928b0c9bd1d2227644f64d9f85a63c4a7e6cfcd0d0136062b88d809f6702547d980969fd719fc4a38ddd1fd544fe33c8593227d458e15691630d02049c6cf916105c63c528b1c6790d02376c3448f592245458633c8ddb0d1243848914bc3978617228afc65b0c3d457612b8de2a2b72f0c2e151598a5e17028abcd931f0d45560c98f1aa2a714b430d51518ada1a1a8a7c1930c6219f28a6c5730c81323688f83a91a5232328a5c2411de1452633e8cb71bca3eac226514798121a226c1c3ab1b0545163018f58a287191c246844ca1f7400c87d80949a0b031c6824f47a23e06c47a35141888a10848318ff09b07360c04d513f86be3c3a890c60f1ef6186a6ddc02501313f8e6768ebb1fc52e4e3448b93172e36ea7b8c3511ee138de87a8e369e6f3cdc34050f7a1ee1a3a6abcd57224219e25c1cd0f1c522e0c7a6513d939e434c4e6513ba1ea34ea89cc68f054a09746a64d018d1e340436d8b48a26f447c2678c791e292cfe273867696ef34a45978b77167e0252633c07318cd2dde6948b2f012a2ddc73451358d02033c79b5133a1ea31ca5a7cdbf05b23dd46ad5131a26201bc02e8ee91a8a025a7bac2d91ee92e265c48b4f188d44c604a809d00ee351264cc3410889334e6698c98a25f30ec3374b7f96fe3c125a1c67d1dd23f048018b431b693f0e11f806f04c2) (ReplayFast.packedGroup 6 0x19ec68c91451a05341633d80651a0a1a3c7ac8681228a41a489d8d631dc63f1c3438fc316a619f42228d2920fa395c2ba8cb0a0d319ec7ac86810d1e41a48a28caf1ea60ab415990e11dc61a1c5a9867d0c62191a5a9c67b0d0201948348f17195e2d4c1328045054a45c27accd050d1e19ec03290691eb2187c7718687200637a46b18d071f8e3bec5a38cd31a8e099402282a5210a2d3c1784de99a0a3fc4616868f04ca19ec0328e7f1bd215d48b28cd31f8e108402282a51976312461f9085017e04c477d817f18763d027accd051a3219ec347906921ea3d642ba8e7f1a753d6633d806522ca3d646814d199a321014340867b223e376c8a286889bb71a3c68c867b223e0fe40328dda9a33447c33d868f1a3219dc7cc8681228a1a241328e0507b22d9c7718d350d0d3e6668c86770cf6019488f8d050d1e0ff47cc86890a5e45ec6948e0301c200f4780825916ca36e268cc67b00ca447c34790691a321a046579137228a1a241328c731a86341c6df8efb02ee01148428d5aa27741a489d51458a5e451430d4d438d1e41a41328d4318e71a3c88f90690cf61a046578f53055a438430d85bd0c81346633d8065223e341434790691fe23464344852f18e645ec8f790f50682109c343867d200637a46254d1987fa447c6ed4d059a0a19ec06c867b00ca342c3478d551a323d4c3204f8f80363e3a634cc691c6935a66b48688a003221c4548ce72326426c8e24b938d122e4c14e813299f338ec8cb4c8f939a42ea700c6890a5e380277fc33b1dfd3b2e34389cf21223b4c7b74f45891a3d128c7c193231d413e690904e99f733ec7658a891d4235ec6478cf89f471a244fc8fa3200143e687c8676a0033a444f48f559d8e35ec5a2cb451ea941a683490010cfa461425c8f4e99ef33dc7244e9399ee3a4a7aacf551d313b2e7658e4ca3533d547264cf999f246a262ccc5919e9469e8d38cf49d7f316475f519da34e3afa640cc81112946668cc8894a33732044494ce5a332224a66eccdd19c933f667e919a99f733ec8ce4c7198e2467a67accf523453afe75f91a299e733cc8d24e979d2e46928f9d1f30d013ca67948688979710945e551fd89b23c528efd11f23bd41862b99060a25715cc895508d8ae642326cfc2f91b3d45b68658680a31b43d430350fd984a43f2680cf531a0137ae6f5867a9bb7376c33c4e399aae38e2661cf53198546566a29072997317fc30d5001a00219fc8349185096a32e2800c67b00ca46148008dd3232a46347e3916d0dd21a3a8b6cd03088a32343204eff86aa3bfa8c9c8a1022a227a8cad1950cf5460e34389cf2122460a8ffc90f111e47fa841cc511c39360621084449f2b2f5c7ca51858d1e41a40dd90010cf60c048c28065232231cc34386410d1236046858d352106334a8c2d069037619ec8a2868900ca376c8c2867d097240a28c2c67b200241a41809185229a01940dd91450d1217f4300919322da47f433f51938cf641a40dd8b67228a1a248008301230a45340328ddb0b1616442fe860101b2342c8c98e092082375c82450698d021a3c180900120d21a048238dcb035643cc063867b00ca40040cc8d9b24061a1c8018163193e0b8415982e31e3e14bc30d4f1f8d12011478f5203860615b429992030b91366e34090471b9606640d5830321e6031c33d80651b3640046ab859307b21a2402282a5235a1a1c7e18b80a35b15b48d64f1f8d122e066278dae9b971a0487980c70cf601948008ce30c36448c858861f1b8614e434486870c1a01141328fc31a6a02fc6e58f05210607345c08f1f20f1411e34080c70cf601946cd90011eb22d9c870846b0c0217f41ea8ce31e36411c092867d1976050c80c8efb0cfe1bf47a450f38d0243cc180868ea1e740048a64d9b8d02366c180868e9b371a046cd90f3018e19ec03290010c82360404a8d291dea3f1c6b191630d1d366e33d8681018e3c6c6cd80650d1e376c344852f0c35366e0638d9b21c143ce34090f306021a3a879d0012299434e4ed90d3139d480e9018648a35b14cc31085c30cc61922678ccf123593cb608b8f4ca1cb309c8724e63980a30447318f2c997f3a2478e5001a0021a2433d8f53197e43cc6528c73230a3d3a879c67b1be2327a800ccbf0cf601947a98c9f1be240a43478f4f0376376a8f1ced719e2478a8f7cb4118e544be318912f1b9139666ab8d40a40f3bec6f88e30997f32fc33e867b0d02481c7a98065213a358c7e3868f060232c46c08e591a52111265fd2071ea619ec0328d631a0e37ac340868f0602019434080c7197e47bc870816320063b8c3434cbf8d1e019406381251eb2448c65f86890d0e3f0c80090f31885482e2b98cb0a4133e7430f52078cf61a3c2b980651b5639f2751cea3233535d66ba919ea40b18b47e450f384b21a2402282a521e63502901c6630c4148064e189bd138a27744eb910d93a64432853d0a70ced42c6299861aa2bf457c32451eb915247ac8d54eb989721362641d1c51eb538467088c831d7143f67a990fc98ab130470a4cbf8a66186a8f6d1ed233d42660409098a2db12d481486411f3236048b650fd97ee43f465f51fb8602190c18185331e0e47ea752cea518aa42c44f851db8d1227ec8ed4dd19ba219da838d071188a1f041cf87c2a3ff22a467751fd80ca46347a98de923d1))) (q (q (ReplayFast.packedGroup 6 0x251c49086790d1e241c406867f218e3da466f87db216a3b7c66e8c81233a245c74e8d671aea3b045998d770da62c341808af715a63f8c1818a8305c2414c0cc819b035e315c8df91c5112222bc74b89131d36359463589c71d4e2d942ba856d0d0e273c614868913f643ec74f91af16de37a444391f49853241c8298f5318523dfc6364c299c9619dc846867a98db251c40686790cfe431c7b48cdf1dbe3374640919d122e3a746b38d751d822ccc6bb91c5112222bc74b89131d36359463589c71d4e434c8da88a919de243c76b8ed1235e270c8dc8ec91ed63b7474a90a7211a19ea5b2c3011ea619028dfd0b5120e414c0cc819b03263d4c438886f1f5a03e40b48887087619044a38f6919be1f6c76f8cdd1902467448b8e9d1ace35d47608b331aee223c4578e9712263a6c6b28c6b138e3a9c2ba856d1b6e025c3438677214e008c7158ce719de243c76b8ed1235646bc8df51ad836625fc33e8193128e248433c8f530d1e241c7608b331aee1b4c586830115ee2b4c7f1830315060b8c1709053101a19fc8638f6919be06640cd81af18f216442c585930d1227ec8d68c4516ca315c45b8c6d0aea15b42b98687139e1f6c85a8edf19ba32048ce89171d3a359c6ba8ccd1bd2221c44788af1d2e244c74d90fb19d24714715886f214e05a46db50fb93ca278c81d81f103f643ec7f98b6b1f8137a62b689cf1d822ccc6bb88b71ed2337c2b987db216a3b7c66e8c81233a245c74e8d671aea33343438c570d123eb46858ca1004a47145b590a71f8222444578e3f1d2e33bc489890f1d363b5c6b28ed118d637a2636cf530d1e0c043204ebd8fb642d475e509b9ed2337c7088cdd1902467448b8e9d1ace35d47608b331aee38ac44888af1d2e244c74d8d6518d6271c75390d3110e40046748cef20ee243c84d8ed71d7a31b28f5d1c523d546b62b08dd696cb19e437c8f5316ca46b4343867f18523d4c33c858b0b22311472785930d121be48ad85390cf60acc7358d6f1b8a19dc64d83811ca237d401b900f200530a633c85bb1852305c7754c298b6216ec33f858b0b2230a43279069183641225b2c58b0b2217f43008b652092306c82085bb1b9d2d962b08dd69e031fd47fa87f29edf1a0406682fd1b0931be33d805d18dd415e2b59056969f40dc5a74df9a14e31128e3ccd719be21e444788a919ce3f648e291c70cfd47566b28eab128e3b5c7ec91d4a21b27144de89db2219349633c83b91a4931ee6728cd719be21e444788af234e245c74e8cf312263a6c7548d7519de243c76b8eab210a31ea668cce519ae337c43c888f115e469c48b8e9d115233cc4898e9b1d5235d4677890f1dae3aac63590d31386380c4f98ea31d823ab46bb8ccd1d4a429c66887f31d8a37e463489ef1edd380e4ec89d7227a26f25b3cd570b262f3c6f14ddb8b22376a702c6511ab53e665869196a393252445b867f1fb2203466b8cdf233622b474b89131d3635946358879111e22a4677890f1dae3b448d789c320a63afc48b8e9d1ace35d47468b331aee271c75390d3150619e46ea91b921d637dc8e485991b4647148538c869bb7159c6fb4b7984ae2de27dac25705e1388e02e8e22a25b44b433f505f8cfa346433c867f0326417c7da8db09a77096c12a9194a22f0d6c88b4f418cf231142c590fe98773bec6f751b19ed2337c8cd88ad1d2e21e444788a919de245474d8eb1123e244476e90b523612ede5db8bc11e55472633f89491fb247228e0cec91d9e47025a2cd4d1bce44ce8998688a22b14bc88a51cb98c24252668ccd719be466c4568e9712263a6c6b28c6b10f2223c4548cef121e3b5c76891af1386275c75f89171d3a359c6ba8ec1166635dc4e38ea721a63a9485383bd0fea3342810c3812041365612e8d9496632cc433c50d7a1ae19fa6eaccd719be466c4568e9712263a6c6b28c6b10f2223c4548cef121e3b5c76891af13863afc48b8e9d1ace35d47608d3d1aee271c75390d31d4a460c8dc8dd5239533fe67f8f129663393c5984c6798ce358a750d05f0fe53dbe7488f6f1af63a848298b44a2cb1a9c6834b4fa0ae393a842ced11d0e25248e391c499a701bc7744f55855a1a3a815c305019a07125ffcbff1d05461e4f68e9119fa461c4f4902b1ea937a68d791daa1a7271c86951718d1e0a6c16b8d8a9ccb0a1c7324f939b023e4a870cd350d0d32be25a83fd09b13c8634385331e4147d66bb91f49fdf377c25c84b51fde19f25c4cb891b69395e2748ee6a3bb0a948ee51b1a3623d6a7a8c52d0c353a3e63b8e8ea29322a48e288909a1f0ae4687518f8cfa463c8a44e419c823d42641ced71daa248476e8e1f190547e630791f89c67082471951319a5244c284cd0990cf92d4e2198339089d3c8679086869ea32c3c7a8513b92923b428facd7523e933fe0c0813499f333e467f5197a32e33fa7f1cfe319fd33b66768cfe9ce318343078e70a0d3364c31051b7a36e3f2267dcf97224133466fc8cd113aa27bc67d4f59915a469a8a2c879190133ee7b78cfaa08719f460c90429ccb08dc7324e3d9c7a19ea865d0cb0d012cf687c8688985f1f043e18c2f2099341670e844c9d9b3adc7664d199a3219ec347857300ca19ec6d58e7c9a33346468280c71a05341668286770cf61a3c8468e7f1679341668c8d05018e340a682cd050d12) (ReplayFast.packedGroup 6 0x2c348cb90310cee06ac63c86791ec6355c2c585930df21a2484d8e830cfe401c5f7902f1b7e0a946a04e83a06219dc63c81930cfa19e46588561206e3a0c5f98e30a13719e42c989fb0d12162c6ab867b18f20f4c84d81930cfa2d54642867696ab32448b3835916a9426e3fa89070cf6414c40686790cfe251c818867722ce0d646a091f3116e36fc06c80e31ab640bc853847f1cb619f449087c3213540c633d806901c2358a7b1c68f1b863d8a873c59f0b72439a7b1c67b0d1e0c040d78f63206232168468cb0a06306cc36981af035646b4347830106062bdc58691971ec640c46618627190a31e433c8677195a44bc7ae8b6d22564492797cc350c4144ae31886791a1644ac64d816b073a3cac7978f97203e2f0465e4b6d88660ce4738912516da37242db8f0ea25f0d6c87e856d19613d7666186271eba31e433c912f070a0c7418d8d231b92364c6459180a25f31e433c8f2b1e1e0fec897859f1a4630147278bb70cfe064c7184cad8cee06cc36981af035646b4347830106062bdc58691971ec640c466186271eba18c433d8c790cf232b47e38def207e47cc77d81651e563c3c1fd8ba1225e3014718512f8c6244bc6e4866f0c2618446df8c131b1e33125d0cba11e662e7c5cd8d1c97432e745d08d1c9e5f3cbc5d18e30995b19dc0d986d3035e06ac8d6868f06020c0c57b8b0d232e3d8c818867b18f219e46568baf23e603645a94baf975e2eb45d58ba90cee18c433d8b9919360e146838d231df605946e48d931d1210f482e8f08995b19dc0d986d3035e06ac8d6868f06020c0c57b8b0d232e3d8c81886310cf625fc63c8679195a221c89285610aea15b47808687139e35245d390371b3a39c46074d49920e203433c8d4919be466c70f8879111e22bc8d389171d8219ec3ed8c9106b20d6c8f988b702661a244fd80e301ae430474b8fc3236222a44898e2f19de3abc76f890f1d5a3aa46418d771aea3aac6668c6b1c7646bc768894902fa251a656c6770cf232b406c91f2995b322c5d3c6791e563c3c5d38f1ca0632a0c63c8c1f184e30948188cad19612e9e5d38bbf1a4641646e451f399220d640974b999c322e6478e4cad8c6219ec4bf85750ada42343438677195a341c685809b23e63bec5a38b531a3e02141cd8f2f1faa3f6c2168c5f23ca3802656c6770ada247c33d90530cf2326c0378e2f195a32441ac8ce10cfe25247ec8d2e995b19e47958f0f1e3a38645d383fb07e616dc5cc8ee51b9134be45b89070cf61f6c4068679025e036470f88871ba933862b086310cf2407c77090ff1e563fa41fd83f30b6e0d3c6e486111c3940c6613816b02ca383c6588575165e11127b1c67b0d1e0c0457b86d3161a465c1818a830fb646b40d9897f035606bc63c86790cfa24840c990b50cfe251c8638f6318c2307c6138c252062338464d8d2f195a412479591291e1d412645b8677120e19ec8298a83101a19e4648835b06a60d3c097868913f6036484d90a71d16332c7dc830b07e63b9430f4cad916e19dc33c90c7216a241c33d90530fb620342b0863b203e3b8479590a719220d6c097868913f6036484d4ce19a0e33840b18575013534be33c867706b2326c8258f2b22533c7470c83fb07e62e9c7278b990b3e44a2670cd0702c63d7a818c67b211a01a468381631ebd3d8e33e81930cfe19ec34791ad0da606ac0d78c790cf2330c3148f63206236fc32786511a823384697835f06b21a24656867704ae098484680691dd23d7a697c6791a5e18b4307866b0c3a167c2dc8d609a5f19fc1818d2f2092167c31785610cd61724299852f0c321a1c3448473198e34d2670c1b312fe19f40c989471242241c3ed90b519ae19fc670880d0cf2431c76f8cdd19021b4c63c81ab0d1e0c04181867b2062193c84a91c5112222bc8d389171d3a359c6ba91ad1b7e35043288ec1166635dc57b8b0d232e414c54188b71f163a5c4898e9b1aca31ac4e38ea718c642dc8da88a919de243c76b8ed1235646bc4438b79214a383c06c909d0cee3fcc62e8e68a16f18b4307866b0b3e35842db8eee98c7241c7608947166635dc6b28c6b138e3a9c45b867b101a19e46488ef7025e19dc06c80e306b6221c34489fb23d633a463190b6a06319fc33c90271ab63cfc818910108ca115c64d813319223caa7f9c135025e05d464890cf0cfd46b61628f53235a18c432351ad8cfa064c33f8f530da631e433c868f06020b8417191ad1fe646fc45b8b650ac2407c2b685690d0e39b47758c17183a114c8198651206139b62de8e6c96cb0c047a98640a1f7434c75289cf0d0e19ec4fd86891506270c8ed8e3b230639a47c64ff38ae619028dfd1ad036619f40c9868f120e1b4c586830115ee2b4c7f18303150606640cd81af18f246fc7f983011ea619028f5c67f218a46d48f54ff38cf219fc33e90530ac2407c2ba856d0ad23f6c77086871a46317c328862d1b823c9c33686770c1a3fcc44390fb10de42540b48421165e111287dc97f128e248440686790cfe431c7b48cdf0fb619f485a8edf19ba32048ce89171d3a359c6ba8ec1166635dc2b689cf199a1a1c2ba8f53238a22444578e9712263a6c6b28c6b138e339c677890f1dae46ac725868913f643ec63d4ff39a1644ac5b58ee8a1f7278c87d81f103f601dc7f98096a37f06cc4bf867d0326)) (q (ReplayFast.packedGroup 6 0x326c734917f1e55377e33f82d7021e377c7a550f785fe43da7c7cf8f0d013ece7aa82cca40334644064b3b9a3219e277fc5311dfd2d764e78ec1110e3da466f919b1eb2245c69e8d77115a3a5c4898eaf1ace35d46668b5916ba424461789c51dbe276c66e91ff22923a947558ed118d646bc4e091829ef73dec6294eb3888a2e7422651f5a336467474689171a7a35dc66e888f115e481c4898eaf1ace35d46668e9b1aca47d463591c51d3e30548d791b523fe3b426becd7d0d0d44ce15291329d7f3afc7468f6919be466c4568e97123234f46bb8edf19ba223c4548cef122a3abc6b38d75199a47048ff91491d663b446b28b3b235e31ac705920099db064c71b4e8f9d1e33b28bcd17919e52da6694844a968b18bc339511d8cf637843538e3c97fb1a040ca82f91e3134461818d38a40f3a5c67988b71bba22a25c1c9c31705399e04c86c301393d167ce8672980b460c621520b8602482a8ecc2d905be39a471e4ff99ff219e27dbcc1f20793fe62c98ff899ff1a3c6e18c891a3237846f78d63026a04bc67f8fb70cfa043c6a091d9225e10cc2168c050c8644947a24c059aae326c6488f0d180a171429485371fbe399a602c569180a481a8eccd57200a1a1c68c8d63193604bc6488f0d1bde378433e8025193a040c658856923b21a2429785c5180a481a8ecc02523b235745c78d1099ff33fc6f750819cd242025b5ce29023a35026b9cfab1ae53cce2998d90a317224470f91c49b5b379c3444d6b9ad619f26b6c57322b1470675f8f6919be3b7c66e8c81115a3a5c48c8e2b112222a467789151d5e359c6ba8e8d1a7a35dc7ad8edd12223ac46b28c6b138e3a9c86991ff238238ac7ad8edd1ed635b470f89209d8b321c8e28f5b1dba3dac7624e379c6e071288cd1190c81440e6f284b90cf940ae8158f470b8140ae182902b019a38de6d38f1497b33d4c5ec4db38a5236cc30e4da79b4e04fc71b8da9088a1a3c1d68677220619ec6d58daca20739fc33d4e379c6e346433c4e37836e06b471b8f532206462c3438dbd0372369c6628f3316d61a3c32386311686317c33e86410ad22ff464d83fd20523dd433d8b671fee346479c4e37a20606e46d381b7198a06b471b8687223a2d142ba823f0c8618cc6588b42968b06e488e8b451c6e1a1c6d381b7198a06b404a8b691f662d0c25c8d19205219e271bd1030372369c09f81b7198a1134222868f193238dc33b8d4d1e26355c5bd8dd9200a2d8c1fe8e790cf1376689c8dd90d1219f47a88fc5884e2d025b1c57516c6355c64c867704e614cc85890050c3a3f141fe8c3320f2018c33c51038372369c09f81b722061a1c8fe8575173d47f68fe867aa207440c0dc8da7036e331434781ad048a025468c86791b86367c6a68f131a5a2dec5a184b920512e7e3478243048a1a1c71b8d190cf20ff46fb909b192b3d5433d4d9f812a35347898d2d16f63eca8c7c67f0cfa050c86b918e9fa73f4c2224b7d80d219da8aec2d522b936ce5f285c4a2073d5433d51fd9fa611126c3cd870d1d3d1e1228f469b4f06dc0d681b91b4e47f288ec68f1b8644745a24e719a8e3d1a8fec67f23fa346433c51fd87fa12d48fe4dad80d2358a73ac6ed2281399e7eb8fda9b4f04fc7e381b90d1e369c7338e751a9a36b433d8d551bc219f403486770c3a1bb42108e709b5b36b433c8fc7205212e46f0867c9ceb369c7aa867a9ccf370c3474da7835a06e46d3868f1f8e19ec68c86791cce36f43238e750cfa37840a18cbb22060acc6d98c42a2071a3c16c90290d1e12d43328db122062df46f14e678cf63f1c7334da796b22d7433d8fc71b4e399e7a98e671b3d369e6de8e75217142b673290ac9b3f19ec3478fc71ea6309c6f08def0cfa367c6d38c949b3f370c6cf4da78c1a369c30f4f33998a02545ecc57517b13316694810108892e8657b9196976f183430f861d186a46062da8dfca0fb41f42224d3f90de34fc4384cbd982e307484a4c15982a306484a4e039386380a7c7c13f1b2d454601291511f1d36b61328dac9e8f14cc3434fa597d23e9263dd1c718f52d3e1e18b4ea1cf16cc8734d959b2a1a3a821cc152085377e6ef8f469f2f3d4c5a44d9f9b3e1a3a7d2cbed1f4944ae616910696db387c8a24e558c6639528dbc115236d443668c8679214a427433b8c9b1ec63c3a59cc01900fa025a668d0b50fb6203433c8687139e3704668512f8cf63fc422686771f8e44ba7d2cfa51e0219e28a4ce9b1d6224844878e1f229233ba882cebf1d1a337464088ad1d2e246469e8d77111e22a467789151d5e359c6ba8ccd23fe243c7688eb1235e359463589c3220a380c59c8e0b22193d762b68df697073a94701867f0d0e273c8c1910d1cd23e845c14f178d023c5c8d68f1a990718c43235155a2aa1a028ffccdd23fe320a6f6c5291bd933e634389cf19f144be0348d62995b19f40a1906c990b19a430e4b558d02067478c51b7821a46da5f9ce03237244347648f6b1dba3d6c450889f02260424705510f8cfa248485a8f6b1c56443a741c67b02863fea762cec91d8a431c4a4504d8cf2164c7e84b47968e4132608cc451822304c3374ea19d421fd284dcd571a99433e2b08569219d3d8e8b391f2a0b319dc8538e8b19963644188830b20b140c60d781b312fe1b4c8d687db0d1e0c041818a8315ee) (ReplayFast.packedGroup 6 0x33769008cdc99bf480466f51cfa402473a89fcd19227d444668c9110a2e748048b95039a0722cea7e8cd191fa13eee68c8fba9adf34646b74c9399262cea87fcd1921fd3c3e68c8f0ea037406c59d50afa15e2cea809d0131675431e8638b3aa1d334648744fdf9fbe2cea803cd19200d3f9e68c8fe69fef3fdc59d5027a04e2cea81bd03716753fb668c8fec9f9f3f3c59d4fd79fae2cea80fd01f167538ae9008e2a9c7f480471f4e95a4023a526bcd2011af1390e9008e429ce739cc59d4e4f9c9e2cea6decc931675368668c8da09b23364459d4d8d9b1a2cea6cccd191b31363e6c78b3a9ae334646b84d519aa22cea881c34f1675377e1a98b3aa0ab0d4459d4f399a323ce2637c3b5167534c66988b3a9e5734647954ca787f62cea82fc35f1675346e68d8b3a995f164459d4fff8b162cea815c5931675450e1ad8b3a9c5b1bc459d4c0986b22cea7a5c3f31675325637c8b3aa22b0fe459d4b7d87fa2cea64cc3d716753eae37b8b3a97630e3459d4ba5870a2cea5e2c387167535ce1db8b3a970f0f1459d4f73877e2cea7e5c3b316752d9e1dc8b3a97130f0459d4f7587a62cea73ac3cb167532761e18b3a996f0eec59d4dc59a323712788cd191e21463e68c8f0e9e1b34647864fef87622cea7c7cf8f0d1d30ee61d867a9f1f3e3c156867a9f1f2cec68c9029060204fc7c7911f1b5a19ec84e90a501b2326c33b8f631e1d36b659d8d570b2636b26f8cd191e1d3ae61528ca09f7b0a947de86889de340a478c4fbf9b222cea59ecb3b19220d7c59e4f7799de33c445b8ddd1eb5353e34790291a9e2cea8c8cb3b069e34d27c0c3371f020eba5eccd570b8d2ffe68c8bfe970b19ec6f78f1316923bec0bb8f34a137096c1598d4c9eab2f045dc8e30a09b3464826510d8cf6036488651339aae36fc6f15029967640a48998c79099e3d5433d909b1ea62e145ec82b30c8e18cc8a691910d0e3ddc7df81bb1de23ae425a8df11fde19dc33e90d7231e32dc64e8e749eef3ddc7ba84b90cfa3ba45c48d7e9f7f2cec84d8f531eaa31e433d91331f7e44642678b671be2427e68c8b3b0ad23fec33b8da1203e3fd46d8509b9b8644cc84d909f1f95426e33d909b01fe37c46f74fcb899e44cc6d38fcb1ee5476618180cd1c6d426e6ab867b18f2426c6a08f77097212d46f8867d0cfe37bc89791d9170e35ca7b9cd19099e370c6d38f0f1e723dcc5e28ba5089a11145ed8b9d17621a4c7d583031b653eae68c84cf1e1e3ce45d28dc31b4e3dcc2268445173a2f6c5e28bb10d2631e471b80cd1b653f2e07f910ca13f19ec64d8df11a0d3d5668c867b099e370c6d383011eaa427c7b9902321363c3a84fc67b1eaa12e433e8f8b0602370c8998d8b1eee427c2268fcb1f564784146868719322df27e5c67b0cfa44cc1618fcaa26744cc59d9115192a3d2c8148c090d1238b434391431a6a19ea716c5330ada170c3338642a2872cec88a8f4b2286369c71691f32056302434490290cf63f0c7ff8d19167619ec2c88c9b1b8a32bc25c8df120bd3ffe33d8df1197540ae68c8b3b228638b47a59115192a302434490292056369c7ff90050d0e329c33b91f31b423c3c6b78c9b004a0e1c81b867f0cf6317c1e38b3518de41546ef91030205329e68c90050d0e32846538fd108e2186a8a1cf4b222a302434491431b7a40143438d350cf536f659d91430cee38b47a59115192a302434490290cf636f471c919121c136f633d81bb211a37c473f8deea2873d2c75c9143167619f47168dbd20521bb433d8df11f9637bc1589140a2872cec88a9029192a3fc45ed8da71c5a47cc7a5844506760ce45e4858b0b2212f48a185611c41450e59d8d19188a40dc69286931dca14a430e4bc99a322cec7ff8da11e1e3f4481b85291fbd38b659d8f4b192a36f48148c791f8e38b45e491430cf6038c861918e97932cec88a90291792355c7168fc71e963024344902b1ea638e46a081bb1eea12e433e8caf0cfe358488e86769ac311146d48c99165e1a1c7748fc30cf52f267168b3b1a323d2c88a8c95205212f47ff8fc7088a11345ed8b9d179243a47e88f110a5214dc7ef8fdb1ac219025e4cbb1167636cc349834f0cee038433d4c099a322cec8148da70a5e164c7e885c51ee630245e49117088a11345ed8b9d0b4a3dc26decd19167644547a58da72052370c6de86890a5e3e1c2c98fd10b8a2f7c5f28f7318122f247b891171d6536f67a590c3167640ac64a91150c66369c7a586430ada370c6de8f530ad215843438fb11e762dcc5c590290cfe31e433d8fc321020b646f88d0c9f63346459d8d29004a19ec2228fc720a2408c7b98fb119fe19fa64acb3b2052325464d8fb3096a19fc25c8e3d0cf93ece7aa867aa09b14bc8264c95860240ac64a8fb30cf5325668c8b3b222a0c0481484b90cfa370c657867f18f23d2c6d382bb192a426c7ae8f0f1e721a1c80e867b1be23d3468790bd01c6451a88ac3031e962fd463c84d8a0572cec2ba8f4b09b231e48158689222a0c0c5fac0cd1c6d40ae5ec902b060644e2815cf4b205615d4320864317ea136433385c697eb2cec1528bd909b215d46ab8e3917ea35041818f750cca18bc68d8cb5188a1a1c62b8d46a0572cec26c8301048615d488a8689054a31e42ba867b1eaa426c8154f4b87fa2cea8bfcd191676))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfa796cde102863cb279fcda11a692e865d08f3f173d353e33d91e1193601a468c86769e7f3cfc34790291a9e447c8b68d3106022bdc58691969a632e842978bed17e234c45f48f3f0d1e40a488f916d1a46172467691370cfe3b8431f8bd49e7f1a3c5be868099b740a40c98f18a2cb32747954ba18d1e2e845be86809743353c5d0868f2052459488f91371f9a336c79f867699b719ec347902922ca447c8658bd5055a43328b2c68f0cf6353c5f68bf11a62317c5f491650326336c0a1918f21fe36648a18ff50cee36c483c82d315ee3e628b2c67b0d1e2fb45f88d310cfe32748b28af7055a3c347398f0f2286433433b4f0d8cf60ab406690cd1bd619dc8a1913d1e1a326c69d51658d1e40a46a780cd22da2c348cb4bd59a9e2bdc586919697430c0c18282fd16162e8279fc67f0cf632743288bed17e234c47028f3f17aa459472591569a9f1a3c6a791df03262df434051df8d1e477c5be8680a3bf19fc64e91df17da2fc4698865123fa142c2cc8f26a3fb19fc6a7865118f21a3c64e91df17da2fc46988c5f17d219ec80b91fd16623cac88f8c9b1f56341c1598ee92006454c34351fd8a1e186a8b2d16523fa44026a7c68f1a9e2df43404d4f9a9e2fd46a78d8d173d353e6a791df17da2fc46988c5f17d21a3c8a083031a46367c29785c9223e15d42b686871b8219ec6698fc31a5245448308c9b193145065be86809a9f353c3409141236e447c34791d9173d45066a7868122821a3a8dbce370d013a7e7608fa51ed2337c443919b233a245c69e8d771dbe33747a888af240e244c7578d671aea3a9c5f88be91f063a6c8ea8c6b18f63a7c438886f182a46bc07d8ed123fe22848db889ea28344548a051df8d1e19ec5be868123be317c066902101c201a48668b5f1aaa3d4c1598d45232a3d5c67550218cf61a3c81091df16fa1a04066830323b231e4676867f193a19445f68bf11a6219dc8a18df10cee2fb45f88d3118be2fa4691906b222a329c7a58f27082e44c427c8f94a3bf408433d8bed17e234c45f48c5f0a5e2e7c691911f222a17242ba8cd31a5242348a88c998cee41ac20b8e84a0431a3c33d8b7d0d02317c5f68bf11a62336c33f90211932326c64e8da10cee038465d8efb173e381463c91d8993343d462f8bed17e234c466d867f193a326c33d8b7d0d02447c64c8fab0ca2477c2978ef31bf6344c2ba907305663c0c68382e5226e405a8efcb7d0d020c0c69c91370246405c65d4cdb993619ec5be86810326050c71e8cbb19b60acc070867723b2450c29790ef223e3f42810c68f0cf62df43409021223e19447d590b51f4a1f6c76f8c9d1936317c8ef8b630606426c89b8ced20e6381479f8f8704822f54343852d22412d8e347867b16fa447c4bf890716c627e47be8bed17e234c47d28f6919be2fa47c18a830a5e348c2e4908d1b06342c2b690610cee221c4e782b31c9638f4683894702ce33328efc68f0cf62df4340911f1f5642d43ed8c9b12fe241c5b18bf117d23e0c7d28f532202322c71e8d63219a381444389471f8e31e478d91d9022e2a0c7c3889f23be14bc82c91c0a0431a3c33d8b7d0d02367c64d8c5f17da2e7c84d91d9019a3ba463c9021232a41cc8018b5f0aea1a1c070852d18fd408666d8efb2041367e1818b9f97da2fc46988be90a5e42aa8fec6771936450c79550798cf60ab488e51ff910e47fa7a8c88f1122221c7d691c49cf3194480b4b63994a22da7a6cc9d1e993766340813f1e2d40866a786812042064c70251478abe343e2998fbea03b1a3c5be8f189ebb3d4c71c903f1e1d3ece44788aea27b0c0c6e18d4c9c2b0c0c71b861f18f245ac70a4db781c201a46db81631975302e6058dc4999b24848fa4cdb978a336c64d8cba9d4f3a9c666913d138933fe0ce8bf49a1b407c8678f89211a19da5c5cc9b00d22cec6e25071a0e242d433e4b3f854a438a689cd13167d371e6e3868e99a7025466980969b8f2df43404d3f90e221bc69f8dc69e23417c8158f1096e737c464d8d62a18b387c8624f3ba23e33b27d8c59b18a145de66b8cdf10f2471c44788af23aa33cc8bb50d980fe4362681cda1182640da5becb7d2052340a759cf631b89308e6118c211e392f9622e846118912f7e7a98e0ea18b431433e4f71a2861a2288bcce71eed35868e28f5a9c47095c6a04b5f8cf62d7c5b08e22a00f30248034d2b84c234aa861cb7d0d1e40a46814e218c1e3e1a849cbef17da18dc849902ea3f715b48fd4e058cfe32747025141860635b68158d6c9e9b3fd47a64ff9a03e190a59dcc090ced45967a98c3b1df6459259ac687161a1a3c34489fb166a33e25aecc951e5548069008b5ca3eb48048fa4ebfa4023afa762d2011d8a2cea8e0d20123813cce7998b3aa31748048c54d199a323fe28ffd20123fd3d8e7b18b3aa2cf459c59d51f3a3e62cea750cea1167540c668c9030a35b34648d64f179a323c5a873cd1921cd45269009148a0b3416459d51eba40247aa882d2012209334668c8cd0a19f3464867510fa402443a75ed2011d793fd67fa8b3a9a4b34646925021a0422cea8e4cd192391376e6ed8b3a966334645984c7b9676480463d50859676480484251c7967648048e34f419a323d026eacb3b24023752896d12d16753c067808b3a969f2d3c59d5001a40240028e2d2012389) (q (ReplayFast.packedGroup 6 0x33227a2c63b1e893e2664e8f2aa2ff19ec7a990cd0cee3d8c7954f4d827e00947b18097223e37c25f0cb7d0d1d31c66388b7d0d1d31c633d80e10cee03647e38da912fe3e947b48cdf0cf60364443919b01c6241c76087db216a3b7c66e8f51200222bc67991a71232244c7578ead1aee31c445b8cef121e3ac47548d751d4e2f82638cc710d023ffc33d80e10cee317c5f4811f18123d3433f8c9d22fe3e2478d8f1718f239e46834f4d8d022fa45f6814303263d348684be19f4a3da466f867b01b2221c8cd90b50fb63b7c66e8f51115e469c071900119e6246448389131d5e31c44bf868101c219dc8b68cef121e3ac47548d750d1e0be45f091af173e31ac6b28eab128e3f648ff4be19ffe241c7d28f6919be3b847ec90d123fe327489d4ee197d22fb45f8867f128e3b4476b89210c62130477050d1a2aa447c6d04b9f8d022e7c7ff867b01c6035c8b68ba113f61a245f48bf106020be457b8d231fea2c3467c4c7197421a244fd890722da19ec06b80e101c603644438b9f0d02049445b8c710cfe251c4bf8fa51ed2337c8cd8117113e3d6448b88ad1d2e244c7578d671aea3b047568d771d4e3ffc33b8c9d1b4244543ed90b51dbe33748a491ff1d5631ac76891af1f8e317c5f48bf121a22bdc34782f91a462c3467c8ff58ada14cc2e450d1836a0b2c8688cd298e319ec0a1897f120e3e947b48cdf01b2221c8cd8117113e3d6448b8ec1115a049445b8e9712263abc7568d770d0245b409e814103562e7c7ff8a8301c219dc07180d71f8e2e844fd868917e22fa47c18da90fb642d476f8cdd1ea247fc8a48eab1d5231c4753868f161a0c0417c8af7232e348c7fa8c831242411463d8ce910e221bc69f8e2b087210c486b8ccb1d16327432883111b423c9c6538f4b0d263b945f0861c9feb2fa45f88d231ffe19dc5d08f531fea38f46d08c9b194e3d2c795910321ee307c612861f20163b947768cc8a1ef2fa466186291ec2404430f918d0c9a30dc79350119b26402c8088ee4973f45b45cf868106061a3a5cfcb7d0d1d45b68b6868116fa1a3a8b6d16d173e2fa45f68bf121ee36f4796868f16fa3bc466d8b5518f219fc770863b1a353cb65d091390d113fd633d8be917da32747fa867f03263cb287bcb9f0cf637ac62f8ba10d121a3c6f3826121ee45b460f813f219a19dc2108da90c3639c42948fd50c3e3ba47ff8ff11b022f7419c8b2f1fbe447c6d050f78cf62e84344916d1a021a3c5cf90cd0cee04fc6d38be917e243dc88f91371e76432c33f8c9d1a4619b47f88d93187e2f447a150f7973e19ec6f58c5f17421a2487b8f3f1ffe40143438d47027e433433b868f1bce09847748be922da330c3158f6523d232a46f88c9b2046335404c4ca98cf62e7c8668677027e3fc479f8fff1b66377c8818ca90926123c2198e1d085a3f7c7d84ca98cf62e7c86686771812440c8b690f717421a2409f8f3f17d2330c7f88d1b0c763ffc62f868f1bce0984774862b1eca47a43ed8d01161a42d44438ad31b4e25fc57b890717e224846918ca91fc619cc337860d1f3a402c84a84c5239132a65f48bf11a462e7c6f58c5f17421a243478de704c2310c8b68d011ffe453415f8c9d1ad63c9c6548c37187a187a8f4cfff17da2fc473991150ae60cf47f885c70c860ebc24a859b17460e8279fcb9f174244e4344516d97421a245cf91391ffe2e7c33d8ba10d121a3c5be916d21962d5488f90050d0e3cfc8a6512d988e076417a8f22a29b19ec5be86810cfe37840a18117221145b67ff867b173e1a3c5be868117d245b48668677229a19fc79d8de1028638f408b806f2259453633d8b9f0d1e2df434090cd0cee3ffc64e914d1b1a36828a6c67b17421a2487b8b9f0d1e0a945a48b7d0d0245b409f914d219a19dc6f590b5190624843ed813d02822fa45f88d2315063ffc569897f15ee241c4fd8c5f032631e40cd81a9128e19b430691e9215217248588e71161a379c3438fe304c22ce483990a119363a7c45b8c0922c947a62ba8cd31a5247a28b6cfff0cf62e84344868f16fa1a0466d8c930cfe401479f8686973f19ec7a990f70d1e0acc7ff914d173e45b462f8ee90cf62df43408ba10d12036489a813f16be40146218687047234d46dd8d319ec6326c6f8516d973e19ec3478b7d0d023ffc5d0868922da324c66d90050cfe1a1c64e8da11a6945b687b867b1ea61a3c5be8681229a317c1598ee917421a245f48bf122da15d42b686871a6a34c48658fcd236e2cbc33f8c791a461944336860d23d134c633d8ba10d1215b43438d351ea61a3c5be868118be0acc77481a90c8e15d415886331fe212546bf8db520c6055c8c48d80a2db43dc7a98640973f317c33d8f5321ee1a3c8a68b7d0d0234e40669169027e44c48ca861d1ff6183433b91e99cee36048f450eb8cf6317c5f48c09024a45fc65d51958566051c0ab9194a1ef19ec87b82ad0d1d43de33d90c30d022e843448c5f0d1e379c1528d2b1aae43dc0c9867f193a43ac7e380e10cee368486186811f1e447c88a8deb1dd2310c11d8b2f088943ae861868121ee064c63c8c3b1c0943de5d086890cf6430c340868f054a34ac87b8de71aae3c646c68be917e2348c8758687173e3cfc33f4b9f8cf6430c3408ba10d122fa488e8de1028619dc08b8f3f225b44b46d04f3f993a) (ReplayFast.packedGroup 6 0x32ec601813722663bec72784590965437e80386810cf6371c7f28dbd0d0e34e469a905f0d113c468038dc70d023f946de867b0ada158480f8687193a3c4486f4fe58d1e3f9488f90070d021b3482f86891e0a19ec658856d21c132c66e38fe5223e401c34086cd20be1a241528cb11e0a19dc020813708b235c437e86510cf6451c79984712162187c343865f16bd3cce7998cb71b8a326c5d9818319753cce7998fbf188a1a1c7288caf05c62dca82fd05f2099451e5f78be7228e47c2782cd71200e1a047f286cd223e19ec6048c9d209a1584344868f228f2f9c5f78dbf054a451a658cd711b7e401c3408fe50d9a447c33d812d01c219dc64e8bef17ce158434791478c5e3ee47198e589ae3401c3408fe50d9a447c33d868f060235c4095812d01c219dc64e8ca517de2f9c62e85610c5e451c3448fbf1f7232c471986870a72355c7e1867d1e0a35046f58e529ae3401c340868f1fca447c6b891fb0d0d35c680386810cf63f9488f86cd0d1e0c0417c8d71194a34d43444d718d1e19ec6048c9d209a35c45f78be70ac218bc8179147168a3efc7de8fb9098a1a1c3088f9b0a7214dc30c8d571bae38cc6d2847321fa40fc5cc90749fcb19ec80386811b8e3c6c7f28f1718f23ff48668677222230ec6f781791ab6119c79a5111a00e1a046e38f170cf63c6c7f28ffd2222433433b8c090d1e370c1818c791f8e03646ad8d0719362cec818902716ba3d0259dcbe70ad232bc64e8b3b1e96329c7b990971b4e180485490110b72187284bc45308ae11ac84b4d5ba00e1a0463c867b1df605e479a8d5b08a6115c2359027212f31f43119096a22319ec88880e101b231c433b5111a00e1a047398c79187637bc0bc8f351ab611a48138caf22213ff66e390070d0219446df868f06060c0478d8c791e2e19ec6528dc30d1235046ab825704c23ff486690510cee30248fb90cf2082457c6418dd71786373433e9037193a14a429b8deb1dd23d2c5eb8e711e1547de33b903117f215a45fb8cb10cfa38646f58d29068247da7fed1150ae63ff43214b45988a348c5a2500796fa1a3a6d3cc09083611ca688cb7d1a221a026e3cdc7027e369c64a868f194a1a248038d5508e219ec30085fd194e3d2c0928ef5089a2e746598d210cfa45b46868e7d19363cac7b98d8f1dca416a6aac67b0c3614a477186871b4e32943449007194e3d2c69a8c0908e641d419c8ef4a00f11bc20d8ee321c219ea785cb2f1e15369e6d3868f0cf604940948127194a1a248038d711e82326c6aa4f418d1e37146f88cb7203e355c6578f411bae0c048325007994a1a2433d8c0908e23b8c69a86869b4f369c803812502523d4c5c58dad1e2a358c63c8c9b170a11a46f84b8b8d1e19ec0928f531ac632943448b8b060247ec34386430c5e34d464ecc091add2e2e80f8b8aa00f19ec8038c9d1b8d401e33d911f025201a45c5904b0cee407c7ba8d571ade1a3c5be8681036a419471c8dd6993b03346528689036a447c0928127193a401c87c8dad1cfe1a3a87cd0050b8e1a1c87c8c091ade300c88c8d62993b3ffc64e8d71200a368459e8686a23338cc347517d9b5a38cc3475007a23e15b42b090069aab355473e917d2232401e2b48687200e43e26b6d1151ad9456681591589c673d4c15686489beb1a2480790351bea00cc7194b5f8b8e170c6ab8e5098bf01ec0628096a39b1a0417d819d236d2fa65f48bf11ffe4732605cc0b231d2e866ab825d1bed346e2b685330b9131c620d8da897c318b43078672967719ec6838def19361a9c59d8f2aa3a313048e8516da2da2f843408c710d1e0c0c88a85731a3531c65f0868118e245b433d8ba10d122fc45f48c5f0d1e0c0c7ff8d231fea1a1c69a8fc31dd22d7c64d8e2d1976400c0a1911f1ae219fa5afcc5f17421a248b6868f0cf62f8434083031ffe2fa45f88d231fea1a1c7e18ee918e22d7c6a38d351e9a3e0c88f81b51f4b3d8c6f84f8398e245b43478b5f18be2e84344867b17c21a041818fff17d22fc417c8d231fea1a1c7e18c4306022bdc586919715061f6c4bf89071f063e948bf867f129245547ec8de10286064c90082df21aa38a28bfd16d17c21a048bf868f06063ffc5f48bf105f2348c7fa868718e22d7c62f8ba10d1219ec7e18c432122273c4bf89071f4a3da466f90b50fb63b7c66e8c811ea222bc8d389171d820c0464189211d3a3ab46bb8ccf15ee2c348cb8a8313f63e0c64e92070ca23c9c4898e9b1d5235d44e289db1d4a359463589c113ae27cc75191a915123b1c748918313da46bc4f190771dc2140c8e58d3e9acb241c7d28f6919be42d43ed8edf19ba3d4464088af240e244c74d867b17421a248b68be10d020c0c7ff8be917e2348c7fa86871a6a35948ea90eb128d3b865f0868122da45fc347830105f2320c49088870cf62e8434483031ffe2fa45f88d231fea1a1c69a8fa51ed2337c85a87db1dbe33747a88907238a445c4878ed71dc24214875d155028643ac45b517f8d1e31c45f08f531bc219ec866867718be358c73480810cfe327464d8deb1bde30ec340916d17421a245f48bf106060a9417c8fff1a4619447fa86871a8e3d348bf81b5165e3e246488ddf220630240988f450b8e17247a585291c0a4064261845f0d26434430f8673183e4812868c67721ca364c7768e79984a))) (q (ReplayFast.packedGroup 6 0x446e6578ee69caf15a465786231cad430e34790c30d020c0488d8dad055a19ea88dc68f2236430c3408301185e447c7eb867d22da34e480d80c5019619ec6cb82ad1be21a247c58deb192230248b38c6f0d0e09147e190bd1f1e171c2e085a90a723ed462182bb1cca0b346238ee91e4607540ed81e51e7a07dc5cb8691027a04ca7dac6891f6a095c5bf4b95887210c43494f8f8d1e446c86186811f1e0c046cb8689185e34e488f8fd70cfa45b480d867b1be230246488c6f0d0e42f47e1824522ce0ab46f58f8b0ae6353412b8ee918860aec7328c47172a06a47f890991afe418c86e8d8102a6462269cc6771a721a3a7ebc68f2236430c3408f8f185e447c69c86771fae44bc2e34fd78d1e446c86186811a7219dc33d82ad1f1e30bc88f8fd717121a3c88d90c30d0234e433b91031c5a3f5c5f88c2f223e3e3c89785c50a6e37b42b48f389faf446c8618681185e447c7c7912f0b8a14dc6f68fdb203637c48818ff1086610b470e8fd709960e5c83f4b9582662e54803512f9bda169c2cc901b1be2440c6ef912e9b2f1a3c88d8c2f223e14bc2e285991a7219dc80d91431be144be70e8ff098df447c8024b518cf6035c6f78b5102613ce6617911f1e721a3c33d82ad223631bc7ed8c450b8e168470e8ff098df31bc70e912e971336847e88b8918de14a429b8e1d225d30be86186811f1e30ba803d0070d1d3e7e7a585a71f3d30be33d90c30d0230bc6e38ca50cfe1a2434790070602365c8db812502ee421a617c68f185e34ac34390b10a6618746198d390cee3fc41a0912b088934ae6958d390ced34ae33d90c30d020c046e18c2f1f2e0ab46d691b71fe234ac7e68e5f1c2e19f42d38f9d084e16642cf8d93201640dc60f91030c3616e48c74d2ba2360914617867b21861a041808dc31b2e050409e91b7116e2b4c44389071d8225fc541867f128e431c7b48cdf2336467448b8d3d1aee34ac34489fb1f86419460f8c270c463e9c64e8ee320fa331471782570fb62c346c589cf1cd2334c76f9091123e333c74e91ed1fa5419633d8d2b0d1242f46e190651fca36ac5bb4fe58cfe19ec8618681060230bc7f88dc31f2e18f48db8c79055a30ec7f28f47192214dc2948f5d1e9616e433791cd0cfa410c70e8fcf17ca3d0a832d0c30d020c0412b90649a5719ec861868106023fc488d8dc3236e0ab46b6852f19723d1c6c5906516f62dda617d11b0cf6430c34083011b8646dc63c88b7185e34ac69c8c890d1235b46be91231b16419412285fb16f640f433e916d239a334c5f68d29206e3262644c8b7191219fc6178d2b0cf6430c3408301236e31e488d82ad1b5a42b46538f4b1dfa1a1c2b690b10a660d0468d8f2122d618746158c0117c630cc6248b4f1fba105c7a18bd108953bf633d90c30d020c046e18efd04ae419277ec67b218622dc6178d2b1dfa446c8568c650d020c046e191b718f20ab46d68ff116ee3d1c2dc8d670c3e45ac85482f71b15359e63c8c3f17093d1e63c861d187e2e12632c67b21861a041808dc3236e31e415685bd1a9a3fc430e8257187e2ddc5c250ad9dfa22dc6448c2f1a56446c33d90c30d020c046e182ad1b5a46dc8028687217a353412b8b77207e3f946488f0e96ef091433d90c30d020c046cb82ad1f8e035c77a907d198a2ddc7348cd3059a19f48568c6520793f9633f8c79026234245c24efda23630bc33d90c30d020c041568dad0ae644547398dab1dfa0cf42e08fe51fe21a1c1d78f47092242f486e867c985f34e433b4d2b8cf6430c4bf89071d8232244a388870cfe431c7b48cdf2336467448b8d3d1aee1a041808dc3055a327472584210fb61a244fd8b0d1bce362c6958257185e3b7c66e888f115e3a5c4898eaf1ace35d47538b4b1cd241f25a5c67b21861a0418091b71b2e050409e8ad32236241c4bf8a8304763f4e64e8c2f0fb610844438d81198a3f4c5978cd30d0e273c5a590d916e219f448f9091214229c470f9177138a31ec8e391c518d6276c67789c113e2243c4eb8ea31dae27b47438e91235e3b1c4de8a8913a627a46bd8eb5150e3b0c75d82f71cf63a3a644c67b21861a041808dc3055a3f346448d8521be19f48458fe523ce15d48468bb70d0e345433b903d1f26353421f907d18c2349c037868904ae42047329171188d30b630d861d185a3732737c61b1cde187288dc68f05fe430c340911b22721a2471291d918f23e3c06682431f0e44f412a867b1a7241cc33b90e520fa3e747349131165e14bc0428cfaa0e71a3c86186811c4a03347c782ff0486446c89e825504b644e43448f870c1a433433b8e4b1b2640f420b867d226241cc788cc9b1d09446e34782ad0cf538963478e25055a19ea712c68f1c4a0cf469c86769c4b430c3408f8f0d1e0bfc89c868922d245ea86ecf8b21ba389488d8d4d1922355c6f850dd8572437288dce25188e446c0984c9d884236a269cc67b055a4332814c303205204fc69c50dfa29e38da7f2c5730c9538be85a8e2f0cf9401e5be868106020ab46c34bed8ac22fb45f38bef205e18bc7198b489b8f371c80386811fca36f486f8c9d17ce2fbc788901d0cf634e482f86891f722f9c63c917d0d1e424c1529132a1bf3c4480386811b8e3f9480e8c791b7a19ec33b80e121be14cc69c806920be37dc6ed85c30d121a3c8be8041054a) (q (ReplayFast.packedGroup 6 0x38e47dd8677214a44fc34383451f222f6482884449f2338dc89f86870aee2f646f386771f221a24739913f0d0e15dc88a8bd91bce336c2998bc70b8144fe33d8bd9227e379c33b513f97b2379c19e9115178a15cc1d7913f1cca038c45b8c6117b2437c85e8e41180e3ebc61d8f711ada1a244fd8d5d168e3acc7779125221a19f46f08ef523e604d478d8df11f9231e46578bbc9deb251c7599053224a248477788871506241c8638f691dea3fc473b8d372412441c2998c35186e30e44e78b0d13ca3cd48cb866723ea171c7088caf1bf13dc666d8f709e870bdc8cb513f98122f147dd8bc7227d399633d8573222a399433b8bc517b2437c7a18cdb1b8e3e046f885c71922328c8928e410cfa36ac333865d187637840988f35193a34227c0ce65178e3d0a7bacc27184a3c725e3cbd921be355c6a08dbf195e19dc7598cdb221a15cc88a8bc5178e377c8818f75067a44941d78f811c3639046cb867d0d8231141c88b97202e396c6088db4972f130c33386930a52170a5e3d1150cee35bc3178e409e8715cc88a8e650cee2f145ec8dc71b5a0cf47a183af0d122f1c5a34e6597b2433268bd1c1232d319e0708c66a27f44545ec90df227e3c3c68b86889f1f3b248ded1af237942f62b98f2897b33d4c71b4f43978a3d0a8ebd1d7235d3dc66a691391aae3dc27a1d1431e1d3dc67b88f0e977b31147278bbd1e8636fc32e8bd91a8131be4438ce89b2f15943178d76a1bf0a9434490f50a5e186a71bc5731e512cd64878ed72365343e299861c9e6f2c348cb50ab8ae635da617cc2f21552df65be8f36a05340a46874dd996fa3762651cca31a1d385670a8d0e99ff33fc6874c5f98be343a7e6cb7d1f99453e8a78d0ea3f747ec6874d399a722cd279dcf3b1a1d3c665be8f18a3eb30bc8fa4ebf985e3afa75cceb91a1d47668ec8d0e9d8b30bc7624bfd96fa2ff2905d20b1a1d470661791c09ad735ac6875031a062343a8d6d1ad1a1d47ae61791ea97e730bc5f95105985e441267ccd3919f12d565be8b549edf2df47b751c9985e472263dcc2f18f537566178dd4a35f30bc8d751ab985e46aa8cbcd39232d33a66178ce8a2d345a46874ce396fa338a884d1091a1d45ce6179172a26b2df489a5137a26e343a649cc931a1d32866508d0e9ddf3bbc6874c7998f2343a764cc2f1d913bd677a8d0e9cc32df47304d899b12343a6c6cd8d1a1d35fe0ca8d0e970b05046874bdb827a343a5d1c0cb1a1d31460628d0e9ff306d46874bc9819a343a608c1931a1d337e0d58d0e9e6306bc6874c0b8336343a826c1a11a1d2ffe0ce8d0e9e372df478d4eb385f2343a6e9c13f1a1d3c565be8f1499b70c0c6874d118c6e35da8bacd0f22ea04fc68851758cf62df48ba8dd9223e3d4c79485690ac2336c833867c99b7343c06c813f0326336c6e98e8305be326c33b8ff71d6545d68ba8dbd9a1e2df433e86310cf6036461d909d193604fc8338d771c8215a42b690cd1b7a19dc8188f631e36447c5ff904d18163cc487e8fdb0882110c5da4dc58c6235da892d1251a1d3fbe7a58fef1b89374633b8dd10626337a7aacf551821337e87e8f1c9c8315cc6bb4d4b9a1e1a3c17c8d4aa1472f9c5f785332145430e86186469aef430c3214c75a1861922794d0c30c8138b67168f289e4b3f1c2225055a0aa3c925bcd05316f13e065e28f809fef45b47fb50cda19a19ea84dd09b0d1d3bfe6538efe967b302459e50579762415a83fcf4b20fd395e5d88e569a4b2e946924fe796ce3f9a75bcd391d6e31d2766cd391d993ab66178ead1aed34f66178d3d1aed391e6178e471aed2cce6178b331aed31d669c8c751c81335e66b8cde9ed33da466f4ea9985e3aa28f6cc2f23d9470e61791c2a34330bc8d04da39ea6358a775c5331dd52fa65f48da2990b32142e251b3985e46ca6f3d0cd0cf5419e86190669a03130433f4d819a1e430c33d8f53219a19dc09f8ff1084e3a0429786890a6e45a421684331b5a31846138d810d1e34046c38de704ae2f2468790c3027e190c2b9867b219a19dc7f884271d0214bc344868f054a34a429485370b6a15b434385751922440c6048b511a0a3fe4265866e9ff3343c34786891b120b3c33f8c471ff212fc628839b013239a415e912c9d03430c7378e810c3530c64388b9510dd2f1e06c8fc708892d1e86186411ea62d1c89c8bc6968f44e46d685c0978f14e469a90c30c823d4c81f864322b236b429b85291be2171c8c88bc70d1e343c6488d6300de37bc31982a51f6a04c46518b471fe239dc6c08c3109222e8c62486931bfe2e545ed8b851afd39ce68790c30cf60a947a990cd0cee36b488a85731ce60cf43218df11922328c6d58faf026238dc22290df088e31e4613867f18623f245c24d39a1862bda8edd05323b5334661787db216a335c66f8879111e22a4677890f1dae1a1c8b68dd51da2316c5ad823f235e334462250818cf60b7c840518796fa376484e4b6193f61a245ad8b612076461a7bdc52f1ef53f5e66e8f50989f343c065803b0282313a617cb7d12fd343e5be8680a1573a5470691c096fb2df4347510da2da166432891d10cf936f609f8dbd1ea636b48864d919b223f6c2b48fff2155368e6d18d0e9aeb32542e44ea99d5235d27d9d19b233a245c74e8eaf1242244c70f8e9710f23eca840c2d92101) (ReplayFast.packedGroup 6 0x15842b48fcd21fe19fa79bc6311b02419a7e6d02919b61f6c85a85610ad23c0476f8ebf22da406c6f88c09116e450c80289cf0d0e335c6e98887170a2f6c8298a831f9a3f6487f8c511292441479b508f99263afc899902922da406c6f88dd3215e377c88185a70b3e16d4847861f0cc63ea466c900b1dca31d47199011060e379c73c508f9926374c443902919b61f6c85a8cd723363afc899916d203637c460488b7233a245c7468fb31d5a22bc74b8913225e248474d8ea91d4e401434391430d123f0c85789fb19222e145ed90531506423c7a98c1f1bce2d4486090c5161a3c4c8cb8c7b1baa47244a3818518224112847c5b51e5136d66088143217236d412b908ea1ab42d46e988870cfe251c86391a11dbe398480091af21aa41ba857cdd3205245b480d8df1220642bc30e8fa920161112899cc931ba6221c8148cdb0fb642d466b919b22da36b48998e39195e40ac158890720ce2c3449091971e0e36942b085b10b763f6c7808be10c363b7c7eb9001115e33cc4898e9b1bba316475490d5121e3b5c8e18e61235e3b447678949128e371c7ec8e83116e429c88750d599de33c445b90d51b9a227c65e8d609b4b1a1c4908dad120e0ac41598d571bc640ac6578dd3110e336c3ed90b519ae466c8b6917d0c5e3c046228edf1fae40044578cf312263a6c72e85391b4a429c7158ddd18b23aa48a7867f128e371c7bb91a1116e243c730900f1dae35328a7c633229e0b6485c4c599d5e3ecc48b90d5113e3162730d0531d4e43ea6eecec11666391c6ee89489d7f40a433b806901c232ec0a1867f128e317c81586891a6a1a1c783c56d0a66343c783917c98bf371c45b90c70cee40a466d90b51ba6221c5c28bdb0fb6414c54190050d0e273c69a801d0d1245642978e21161a15d465c91b5232e317c4838ebe9927324c730867d21360ac40718dad1f4a379c33b4e61a0523c6463c8c930c62419c7a98e391f2e4334852866f225e19da84dd02919b63c6463c8c9322da2fb484d8e610d1245646a3857521de19da730d09b1e3231e45f6916d192634d46a389fb161a40a4649916d19b63c6463c8e610cfe2fb484d8d351b8e2cfc6fb8947116e1f6c85a8cd7218e3b7c66e8e0d233a3a347eb88af240e246469e8f251b5a2d247d28fc701b2035c443900119de245475791ed1d4e33f4316863112423a6c8d090bd188a395c8da90c5238a3d6c76e89111dae3b448d78cf8a17b324c8b68d351a8e42f267ed0291a6a324c8b690371be2377c8818d471e3231e433786710b4e44bc66c90bd920e42f266ccfdb188a31d431190109e4b324c8b68f1918f22fb484d8d351e4a351e81591989e4b3d4c833890722da3c6463c8e610cfe2fb484d8d35206e371c59f8df7192642f47ed8c45195e446c6f8831919223d8c6518f24a17b39844a3867f1b8e22dc8148cdb0fb642d466b90c71dbe3374706919d1d1a3f5c4579207123234f44898eaf23da3a9c4908e9b2342414c8538e2b232e43ec85e91aea01f24843ed900e9bef40a4649856d1bee39fc6d6500f9ed6443c76e91931a7e3af2850cba318a2278c81d90a1201e351c66c8c42a13740a464986870ada37dc71c909aa17b3b4476b890f222e33bc4438fad1c7d43be03490eea1371a1c2b68f289a9b3b3c8d750ef9ff600740b1809899b744fc3475029a052336c3475029a05243bc8b48d4d213540a64838ec120ce24845e4868f19b619f47e68947166640a444390bd0fb642d466b867f1b8e22dc7d991ed1d4e466c8638edf1fae22bc90389131d3646848698ea523b231e48b48d4d17da18748b6861b161a465c67e8689227236541588dbf200233bc4878ed71da246bc70189f31b6e19dc7d4903716c244c4809844b1842364c61f8bd11e69308633b8e571842444c81790271992440c7768bbb20fe3b925b0c6770d1245b45b0915d18d234fc76491c51ed63b7475e8f5b214e430472b902e9b6f1a2412e91d917923fec6db8041232a09d45bf4cfd920e3b04833892117921a3c66d867d1f9a251c5999029110e42f43ed90b519ae19fc6e388b71f6647b4753919b218e3b7c7eb88af240e244c74d91a121a63a948b4861d0c1e45b48ec8c790c3641ac65c8cbd236a47148ff8f5b1d0e3b748d78f6b1c063b244f98c6913de33f46be8677211a01a47fd8c751df6058c32d8f351cce30fc5e68b689afb40ac309861120a63ea481b8d7d1dfe450c8cc914b1e963a14806901117ae0ce47b98c4d0a163e8a877d16917923d4c86686770d1e44fc66d90290c3644e46a6861d183e1a245bd860d21ca364c81e867d21de44c47884e7b8cfe221c8da909523fe47148d54d4da1ea186a5bdcf1316f6353267bca8319ee2a1c73d8c771d9a3adc72290531d262a126eed0c71ed23abc7d98917116e377462c511598423322787d11f1e1d46668a190371be134c64a491c09f4b40fc7d250a581b242946b18d310ced38368cd8e0d233144fe89f867f22ea19ec88a90bd1ea636ac33e8bc91ede433433b8da921ca38526d5cdab1bc144562b99115241619ec89f867f22ea437c6b690bd1aee39fc3448e391bee1a1c5e28677223a18c433e4bc58ae644545e2833d1f0a0ebc6d58b46a41719ec89f867f241642ac2b98e1b1cfe19f48a78e3d0286022c6da513f8cf6445489f868717b2437c71b8f9123f6)))) (q (q (ReplayFast.packedGroup 6 0x22a44898e9b1d523a9c8a78c751fb6429c71590d72376180448788b71c85453e319914f1c4642e2721c56d1fb6429c7158b669bdf324c81491810d1e2c348cb8fd919b61f6c85a8cd722ea221c8cd8f591d1a22b40a190e70cee318460b916d20a62a0c7a98907183e38f448b8fd500de3a8476f8fd722f222a44898eaf1d5a37bc71590d7237624844878e1f224a3ac4721856d1d523b5475391c31706474480f8ee58b6e16c46d04b83a1a6252476891af170537be814806f1bde439c33b8c9319963a2c853830b06223f6c6228b45205e3b9462e8f9f098a39a4840868904ae2daa86bcfd919b61f6c85a8cd722ea221c8cd8f59122e3a344568edf1fae45e44898eaf1d5a3a6c7548ea7115238f40378deb0286414c71591bb121e3b5c8e191db1a7e435c6e388b71d0e448c77191af21f5476e8698ea522ea221c8298a831c863dac76791af1386476c8dc8c431d8a460c77588b6a303050c7ec902919b61f6c85a8cd722da324c829868f22ea221c8cd8f59115a439c8c080e3218a471c67989191aea3f6c6228b45120e449462e862f1b26244c4908e3321123abc6ee8e9b1c7a321c754806f1cd247147538ea12376390c4878ed51ed6470c76791af23b62c348cb51db9386434c8ba88871506476c8dc8ca5116e3b126bad18101c6035c8148d750d1e2fbc7808b0d232e187c7ec8cdb0fb642d466b9175110e466c7ac88ad218a471c67989191d1a050c87390a71c5646ec48a8eaf1d5a390c4888eb11d523a9c33b860d18ae221c8298a830c3642c481e852f0d0e273c490868913f63f0c76b8b67238622dc85d8dc7227646ba8c0c1430d1e439c8b68d31214e460458691969a633f6c622862f1c6637ba8c0cfd92052336c3ed90b519ae35d43479175110e466c7ac88ad028632ec0378ea11dbe3f5c8bc89191d1a22a471591bb122a3abc756805d1936439c33b905315062fbc30d85330a5e46043069095207a390c49089111d363b5c75491c31d4e30145b391af116e34c47684d75828635d4873c06901c232ea6bad02922da35d45f78f011fb2336c3ed90b519ae1a3c8ba888723363d6474688ad161a465c5418677174a429c6438e2b1fae339c8dd9179123224547578ead1f5218748c0cfd92052336c3ed90b519ae45d4443919b1eb222b46438fd722f224647468f011c56339c8dd89151d5e3ab48298a830a6614bc343868913f63f0c8c089211d36439c3398633217240ec483890f1dae3aa4692cea719d222dc8d98d319b8e2522873cf0120a616cc2dc90e721fe241c45b8d30a303324c8c0912496cf315c76b91c3180a46bc4838e86980b434c75289c323b630127d4cba517de1a3c8ba88871fb2414c30686111f52186484a903d1c8624844888e9b1dae3aa48e18ea716ce34946a389fb202640447f78c09116e46346bc860b1d9e3d9c8d78cc11fd5404e19d901296cf2e9464a8f4b194e40448818b671e5535d67ed8d23168a18646ba8d9099271a3c6e18c931ba63afc33e863120ce35dc7a98f97219a19dc7f884271d0216d42de8dfd1b02364a75fcc931ba6221c8148cdb0fb645b485a8cd723363afc88f8c951b1a3cec89b8f4b194e19fc4a38bed218e371c76f88b71fae467445792071d1a246469e8e4f1cea19dc81b90ed21e2187430f8f870b7219b46e4866b120e2d24490862d1f66244c58682b11d3647b486a9196a1e31a1c8b69029223e325473a8677206e329c7a58dd31f5243c42de8fdb0c364454881830d18463c7480691910a12313288ac6771f523b94808900b060e4452878c6771f521844343916d206e374c443902919b61f6c85a8cd72336371c45b919d1d1a431c76f8fd7115e481c48c8d3d20a62a0c4838fb3122647b487891232322318472b9001188a33bc853890f1d624684586919723823984450889f235e118c7688d0512423b5a8c8c6891f52374c80891911e5543c681489070c1e371c45b90c71ba6221c66d87db20a62a0c878861918ea416460f91b5161a345a876c6770cfe374c814856d1dc643b468783411a36197c7d48c2108962f2c6c94e7599b601a4070908d1976368c0b18e7518e9393e8148ebf1e7619fc66d8d8d192a447c80f8e4f0cee01a47fd90cd02c638cc73ad0030d0e3b8c8788d0e9c9f40a475f8f3b0cfe251c6498dd3110e336c3ed90b519ae466c6e388b7233a3a348638edf1fae22bc90389191a7a241c7d991ed1d4e244c89b8bed1c9e316c66e8d8d20a62a0c72b8e751ea63e5c6f38deb1f962c345bd8c43229247fc8cb91a11da2470486991af21123a944e18d931a1e460a73ad0291c9e395c80f89071cea371c45b8cdb0fb642d48638edf1816325466b8dd3110e2e145ed905315062d3c63a911b0d0e273c31684e3236a441458691969d7f40a466d90b522da324c6e988870fb63afc8998ded203637c48818ddf1ae6241c8474d7399ae223c7eb88791dbe21c443787f50fe635cc5ca508f99263afc8999029200a45b480d8df1181222dc847914319221a1c66d8dd3110e1f6c85a8cd7233622bc74b8913215e14e41588fb51b42038c630919d122e3a347d98ead13f6273c8298a8323c23784734867f128e4244863901f169247b466789c50b8e276c8978ea51f9645cc58691969f973f2c45091b5094640343168670a11f324c75f9133205245b480d908f0b8e) (q (ReplayFast.packedGroup 6 0x3e7e33b8bb10ad232bc5f3852f1a8e450c7cf84e30b92447c65385a519c632648358f870dda184c65f4e21920e3b0466d87db216a335c8298a8300d23a0c86691e10cfe251c71990c52182431c6e38b330c5a45147ac8edf116e22b448b8fd7238a3a5c74e88a9122647b46778e9b1d4e243c8d08ed7138e46ac4438ce31d72447c8ac868898df46042b486231e5146068148c93230219fc4a38c6f1ea6241c6f38e2118c21a3c6138c1f184a2c348cb8d23214e2fbc88f8ce322463e2e4438ed497df379c8538bef0cee371c8b68d470d120a9476a88871ba63e2c72c90a49dab336c85a87db218e38ac6e388b719ae3b7c66e8e0d233a3a347eb88af240e246469e89131d5e47b475390531506470488b9193121e34fc7588ebd23423b748698ed51da246bc4e190fb237215b47649125201d3e2e33b8f8b1ba60364671909d1ec62e440478bb51bca0d0483d81029a4745b47ed8c450c5e35da710d181128e19fc6e388b72052336c3ed90b519ae431c76f8cdd1c1a46747468fd7115e481c48c8d3d18de241c4898eaf23da3a9c7a98de722da414c5418e21188a348c5a2916117c2364c49091b521123a6c8d090d31f1e2c348cb4e218d1e40a466d8c6f1ea6379c33b8ba5214e460433f8cb7128e371c45b87db216a335c8638edf19ba38348ce8e8d1fae22bc90389191a7a241c4898eaf23da3a9c7c58c9320a62a0c7108fa5161a330c8cb86291ec240348c688a9229247046178cef2342221c76e890f21a63b547c78ed1124246bc892856d1a7146366e388a1113e46d46ff845f17c246342d98c52a01b32dc6d04fa5a30219fc4a38c6f120e3d4c6f38677196e429c5d28e21223e3d2c78d8ce31f4a2c348cb4fa5910e429c33b867f1b8e22dc86389472052336c85a87db20a62a0c7d291c1124222848068c549c43371c45b90c72052336c85a87db20a62a0c68c8b0d223e465c67188871c4246d48e04c6fa30245b48048c6f128e19fc6e388b72052336c3ed90b519ae431c76f8cdd1c1a46747468fd7115e481c48c8d3d20ce248474e91ed1d4e324c3478b0d232e32dc5f7916d1506241c4898e9b2342271c81282a51cf647ac78d911f21c547ae4a3867f1b8e22dc85a8cd7218e3b7c66e8e0d233a3f5c457920712323a748f6890712263a6c8d089c71d1a34f475390531ba63fe44438fa500d242348f08c750c5a47aa7d2cdd3110e251c33f8dc7116e42d466b90c71dbe3374706919d1fae22bc90389191d3a47b448389131d3646848698e8d1a7a3a9c82990a71c563e3c88b90c1236a243c8f091f900de2d9a871c68f054a251c33f8dc7116e40a466d87db216a335c8638edf19ba38348ce8fd7115e481c48c906712423a748f689131d3646848698e8d1a7a3a9c586919720a62a0c8718677214e3e3c86082b11f493e3e66b8edf1fae22a46178cef1dba243c76a8f6b1da23e3a7d2c68f218246d4071862d17c23e942d88c749cf719fc6e38e7b223e3fe46a38edaa04b251c33f8dc7116e40a466d87db216a335c8638edf19ba38348ce8fd7115e481c48c89211d3a47b448389131d3646844e38e8d1a7a3a9c649916d15061a2473d911f1a8e409433b82e1219939ee33f8dc7116e414c67191231c4217ec73d5025a0521a2481589f9128e19fc6e388b719b61f6c85a8cd7218e3b7c66e8e0d233a3a347eb88af240e246469e89211d3a47b4753890712263a6c8d090d31d4a45b48298a831a8e45648128d4f0cee317c8468687139e430477b8df318a22e8c8b980311f423de47054c6fa30245b48048c1718de41ac3444c6f920e31bc60b906a9db7438c33b4c6f928e419c490867f2052336c3ed90b519ae431c76f8cdd1c1a3f5c457920712263a6c8d0868f054a31846e388b7233a3a3448c8d3d1d3a47b47538c93161a465c62b9053150627ec63781451db6429c0348ca1167e0104866900117b62e147fc82e319de243c76b8ed1235e0acc6d78c8e9db7251c33f8dc7116e40a466d87db216a335c8638edf19ba38348ce8fd7115e481c48c906712423a748f689131d3646848698c611d1a34f47538b0d232e414c5418e2b1db6221c8e0900f222e464c764890f1a7e3b5c84291bc9db719fc34782a51b8e2fbc6718eb91946447c33b8c911add31be490867f216a335c8638edf19ba38347eb88af240e244c74d89471b8e22dc8ce8e8d123234f474e91ed1d4e439c8538e2b1a0e31bc76d888701b237647d68cbb18a22e8c0438e3f1ab233bc7138b349db742d4715892119ae3b7c7eb91c119d23b6c83b4c6f92423e2c707907718dd341e159806f1a0d460681491810d1e2c348cb8def120e3f6466d87db216a335c8ba888723363d6448b8e8d20ce248474e8ead0286439c8b69009214e19dc72589fb0d1222b46308c1720a62a0c71e82b31d423b7c7eb91791152244c74d8ea91a623e3483b8e2b237642cc69250099fb631143178c74a0ef40ec83b90089a633f6466d87db216a335c8ba888723363d6448b8e8d1d3a3ab445682b31d423b7c7eb917912263a6c7548ea71152050c873916d20a62a0c02e81591a62429c71591bb121e3b5c8e18d2523b641dc69f4e3d9fb2336c3ed90b519ae45d4443919b1eb2245c746906712423a74756814321ce19dc7258689054a22b46308c1722da414c5418e3d00de3a8476f8fd722f2) (ReplayFast.packedGroup 6 0x1a3c8338921161a241c6f38deb1d3a465c489867723da3a6c75391a121a6450c6578cb7214e3e3c450889f08be119463e8c611c963b5444390171c1d32be8298fdb205e31d462d8caf1762395c82b911b0c5a138c8da91d71809450e66d87db216a335c8638edf1fae337470688af240e371c45b919d12323a748f6890712263a6c8d090d31d1a34f47538de70cee45b48298a831b7e193c5e791431fb6402463a8be71cae18b462491b51f1d450e6e389070cee32dc8538ba51e5632447b1914322ce328c0718f8a97d72fac6678c6f0b763ca2637cc6f17d6187432d90c2999f2fac8338c93205231bc6df868f161a465c8b68907199e3c6c8028ded0d0e406c297915921b62fec2b485ff1a8e3fdc33b8d351d06409280dc2b105c60b841598ec11242336c3ed90b519ae45b48298a830d1227ec69a901b1be2324460491031bbe22dc6518887233635cc7d988af1c8e3a5c4898e9b1d523a9c7fc8f631726035c0aa8d3f20ee31ea7fcc689189e2f6c7fc90351b5e055c0ac8b8d1ab235a45a681309e37336c3478ccf05620b8c17082b3120e419c490911f1e36338c5ed8b85110e3e7c7fa868719723d2c0348df520053d2e66d8dbf0d1e447c78d8f9f1fea1a1c8338921120e333c15982b119c6221c65c86891a6a2e145ed82e10fb642d466b916d1e96172463a86330c5a18bc32d861f186a31246438fd720023ac445b8dc7024e36d433f4eb199b61f6c85a8cd72336321c7eb88af120e3b044908fb31c8e33bc74b890f12263b5c75891c31d52398486a91af21723b3c81c900e989342248538c491cae31127a5d11f19c6329c7a5916d0ac215a47ed85bd1fee40dc30d861d222a440c7954cb999b61f6c85a8cd723363b048b69053150632942978cb922463e1c45b85c9218a43047d985610ad23f6c84691c7115a37547238f01214e19dc6778e97128e244c7d44ccf920e419c66d8dbf0d1e45b45418de71bd619dc667911f1e363f846e18f9f0c9e35047fa8e2b0a5e450c86785c89c5724847608ce3110e1f6c85a8cd71b8e22dc7d98e472336431c76f8fd7115e3a5c4898e9b1d523a9c33b916d20a61a244fd826104ae310c62e8e2b0ad2395c63a90950c5a453c8da894719a1333e33b8ec120ce248466d8dbf0d1e1f6c85a8cd722da2a0c8028ded20361a1c4e78df11922459c60491031bbe450c6a088b719461a24443826104ae35cc7d98c431c8e31748488ccf1c5615a42e3865d18e938ae66b8fb3233622bc74b89131d363aa482990091e02429c7158ce723a62d9a5f5cc93205231bc6df868f161a465c8b68f531bce37ac33b8beb192a2f3c80d8df122ce450c6a0868904c2095c6218c5d1fee36825e7cd5720562f3c6a04c95a052324c6378dbf0d1e2c348cb8beb1ea6447c64a8f4b194e3c6c6718fe1110e370c37e8d411f3e3fd47ce9125124243f27cecca71e96447c66d8f531bce19dc8b685750ac23f6c31d901f0b7a40dc3358d151f3a186c30886130c1e439488a8e81165e307c744910317ca3744243808320a943f63278cdb1ea6379c33b8deb0d1e172429785290d1243f4756826104ae21c460a8c311dd239c488391031ebe2cbc64d8e189d5b241c66d87db216a335c6e388b71f663b048cd919d122e3ab48638edf1fae22bc74b89131d363aa4753868f20a62a0c8e791c519de243c76b8e87238646bc86989c316f23a9487d4f9f8b72197c30e4beb920e3b0466d8f531bd6379c6df868f0fb642d466b916d20a62a0c5f58c5b195e15a45fc86231f3e44943448921054a350412b8c43228a447c78d8ce31fc2221c8638dc70c9e466c76f88b7212a3f5c8e28fb3115e445c7238e97121e244c76b8e9b1d0e3aa48e191af1d4e301465a865f1a35451666d868f0d120a947a98de70cee241c7608deb0fb642d466b9053150636445f48ded0b8e37c429b8687139e169c6488c092206424445b8ca31862221c8a291c9239e35cc7d990c719de22bc7238edf121e3a5c66791c51dae244c7438e9b235e3aa48e18c0498df31bc586919698df31bc81491810d1e324c2b49125124232bc7108677176232f46e980d919c63d8c7874cbda05245b48c08c930d1e15a4892892118de38847cf89fb0d1219dc5d889071d8232bc62d8beb19b61f6c85a8cd720a62a0c443919b197a36445f48ded0b8e37c429b85a71812440c45b8d731f6622bc7238e9712263a6c7548ea71862471c63d91c919de40ec863890f1dbe3b5c8e291c31d0e434c8d78ea5138643ee8c190fb1cd2478265ed02919b61f6c85a8cd7110e466c8c0868f22da324c2b49125124231bc7108f9f0d120a944fd89071d82316c8298a83197a364c30e861f1a1e16e44e78be10ce631246e68c39186e22dc45089e51f6622b47238e9712263a6c7548ea718f64314158914f0cfe251c8638edf23e932f68148cdb223e3c6c3ed90b519ae221c8cd916d2302324c3478569224a24846378e211f3e27ec3448677120e32bc62d90531506307465e8417211221e48e38c87111e47144578cf3122631646ee8e9b1d523a9c5e98ee709be2fdc3438c750c663af47748b431956405275ec7db216a471c66b919b10f2223c4578cf312263a6c64391c5207240ec75e91e31a493b9e33b8bb118b63b9c78e8cc91ea6302469483411bd622dc3438fc1207633a25e9cbd31fe1))) (q (q (ReplayFast.packedGroup 6 0x1a1c3478ba318a2371c8868eb30562038c8f081c91bd640fc04780911aa637c46488fb502623cf46218b3716ae384a6d0d01f1b412fee886868f1d6633fc6c68c84a24733fc891870317f64662683ccff221a1a3c7598d8d200a1a1c69a868922461c0c6424d4b99fe4014343868f16b22d6c1598fc30d12448c3818bfb1a8e319c33b509fa07a1a3c6e18143213e352c68390e69a9744346ab8d4aa1cf1a3c0a190e70cee44341698eb31b1a36848a68db101563544836514da21a1a3c7598cff1b1a050c87386771b4245341698f1917b6370c78a8ba3203e2e1c8ac85c118ea06443448633023236d28a6c68f0286439c33b910d05a63acc6e18f191b1a3d4c71c914d1bc2368408b90c8a13f1a3c81e814321ce19dc88682d31d66370c6c68d111fe212548618d771c72427a81ec67d207a44343478eb31e32363479b4d118ac2344281ec67d207a30746908d930c3d348633e903d183a44343478eb31a42430c7a98de70cee3fc4737852f1aee1a242da8dc31f2e30cc6c48d011c0d3486318867ca07b40f46908677221601a46d190669b8f371c6528689221a19fc6c4867f21621a1c719916d0cfa3d4c83350b1a21a1a3c7598d7f1b1a3294344856d21622e8487a8d4a9c6738cc886868f0cfe2ff4656867d0286046c8844cad8c6235da719c68f1b863f6c62b85750d1e32943448fc3221a3acc33f8d7f1b1a45d47198d5704ae32b46218c1b21d23294344868f227e302433b904b003a072c59e809922162dd46a98c2c9c67352c8864e559caa38ca8c5d18b1ea219f267fc68f19fe19dc8ec8e7f219933fe8ec868f221a3acc67f867d179245a4794861b0c3a307c6198b7d20794766347913f221a3acc67f867d179247642ba856d22d21a1c5be861b1a2a109c5a0868904ba3654105916e9837307460d8c17209d4436886867f17d63f647724beb97d619f483386311aee443433f8f531bce19dc6df868f22ea2f3c76090290b7a3cbc7db5029a05236fc3478beb0cfa419c7a98bcf1bce19dc3188d770ad215846f68da11a06304c7aa8fdb09963f9a760c5690ac219f4318860d0cc23edc7aa8da09dcb2fac33e9067205218c46bb8f531bce19dc77284c91d821664339860d0c2243947ff8dbd0d1d3ffe7ff8bf116a63edc6c88da10a6e3f7a7dbc5bd1f6d3b065f5891f0cfa419c4838ec1205218c46bb85690ac23c047b48b6d1eb2245c74e8e47221a25248f68ea7115a19fc70f88790ada1a1c66d8f531bce324c3ed9053150641c47ed8edf214e462c71f8e9522f233c4489890f1d363b5c8d08ed121a646bc75289c3206240ac3478b0d0d122f3c8cb8fc323064202818d02917d619f43188d770ac2336c8338f531bce19dc81b8fdb1dca132c2b48c9320623f44339860d0c223f9c88f85bd19c63ede7db861a9fcf19f47f38da11be22ee45e08ddf1df13f462b485610cfa18c42d285b50b6e3f447f38da11bbe38747314ee58ad2158433e86311eaa3b94337510d97d619f48338f531bce19dc3188d770ac244342608fdb206e3fa423f8433085a38c45dd8397192e474433885a50b6e16c48728fe720163fb264bc67d09823fa42168433086a19dc3278c97183e3dd47ea9103224d2fae649902919b61f6c8298a8322da42d466b8beb235a304433f8947218e371c76f88b719ba3f5c70688af233a481c74689191a7a450c483868f1226379c5868eaf0cee465c8f68ea718f236fc3278bcf1e62221c66f9149238247fc8d090a71da2434c7ed91af224a270c49091b91d923dac76e8f5b238a305484a8c4918c2167c8518e610a5e172266fc68f19be2284252903117f2188c79590c101c63d8a798d1ad1b7e2f3c608867f0c9e251c6e388b7216a335c8638edf19ba38348ce8e8d1fae22bc90389191a7a241c4898eaf23da3a9c6f386771bd6337c79880d91916461c5ef8f6300de05944908e9b23423e3c45084a51e553e3e8698ea50cee335c76f8fd722da414c4548f8f19de422448791dd1dae350476891af13862de46218c5d230647e46244c7997d630444a3867f1b8e22dc8148cdb0fb642d466b90c71dbe3374706919d1d1a3f5c4579207123234f48a1890712263abc8f68ea719261a3c5869197235a379c33b8deb18f245b48298a83174a3f6c817912518b6188c4908e9b2342434c6ff88a91f1e33bc8448ccb1d16243c6c98c7d062219b460c85a50b4e3dec4fd91ab1dae46cc06c89e51876310479a51ab928e3f5c33f8cdd1c1a22bc903919d1232244c75791ed1d3646844e38e8d1a7a3a9c8298a83110e47fc76891af235630148e28be9194e30c26ffc8a1113e117c6ff8c7c974b336c6498beb235a450c6f386770d1e304433f8f31174a44940b2816b23a231542ba8e0f0b4a169c2db85b10c2643945978b531fd92e968148cdb19262fac8d691431bce19dc5d290a71822251c33f8dc7116e1f6c85a8cd7218e3b7c66e8e0d233a3a347eb88af240e246469e890712263abc8f68ea70d1e2c348cb8cdf18f2414c54189211d3646848698f8f1142227c8c9845f08ca31f46308c27184a34fc71f8cef121e3b5c76891af138646e4764900f110e03647b18e19068241ac730514397d630444a3867f1b8e22dc8148cdb0fb642d466b90c71dbe3374706919d1d1a3f5c4579207123234f46498cdf235a31e48b690531506) (ReplayFast.packedGroup 4 0x363667f868f221a3acc6c68dc3207a427c6ab8dad1bc60acc15882cf05a23ba471c916d22fa3954319906d188635ac0a28c47171e397417a8e711e4545b6347910d05a23ba4167916d0aea15b47ed868718ae41b46218145057e44b271cd09f20561a24886868f1d66370c71c8dad207a39fc861856d092a1a1c7f88d34a13f427c33f903d22da44343478eb319fe36346d98d071e3234447f89037084e1254249848f1be235dc74091031bbe407c2da90829e333c6430f8da1221a1a3c7598cff1b1a15a433485c69e3344343478eb319fe44fc6c68f19207a45b484f867f1a96341c89189fb128e371c45b88870fb642d466b919b233a431c76f8cdd231622bc74b891912423a748f6890712263a6c8d090d31e2a370c5ed8bfb17464004677890f1dae3b448d78e0313e63a8c3448e8d1a7a3a9c80289cf0d0e2b4c5418619159236842b48e570b8e395486290c1205a42fc60291c51eb63b6476e8f6b1d9231a44f78e911d8e2a246af8c4321220afc7658ed3214235ec7b68cf69abf1a24347910d1d66357a6d0d03d221a1a3c7598d8d22da341c89186891abe40f4886868f1d66363484f867f22da352c6838da11caa31746214e558d1e39546f54c5d8d1e44347598d8d207a45b484f867f1a0e317481b90fe974714e43448cff200a)) (q (ReplayFast.packedGroup 3 0x22dc70f88870fb615a47e18e2f238e33bc4878ed71da246bc54190c71dbe47148268d3319ca46747b48879111e22bc74b89191d3a47b448a8e9b2342434c6278e8d16663a9c4e18bf31d663d0c6c38f5320cd407e8868d8d1afe19fc6e2901f0aea2ffc33e868f227e14bc6468c9b00d219dc68c911f1a2a3f1430d4c8d99fe4434646902b0a5e3212646c52f191a37127e1cdc50ada1a1c347806f1f861a242978dad191b32348bd4dad99fe1a3c6e2856d0d0e3f0c344852f221a3acc1598dad00de2d6c5ac8d8d1afe19fc80f856117fe19f42e28c671ac619dc7e38d471a3230347164dc5a21a36345ff8dc50cf9) (ReplayFast.packedGroup 2 0x19ec886868f1d6633fc6c691351b8e1a24815852f1909371e6e3910d0d1e3acc6c68dd316aa19f468891750cfe44d41528eb9194619dc6488d6e9b1b44346c68d7f0cfe371467f856d0d0e1a3c89f8dc7203e1a2458689cf17fe19f44838947123e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x19202010200000000111102000000000000010000000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x19202010200000000111102000000000000010000000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x19202010200000000111102000000000000010000000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 112, 169, 176, 180, 184, 188, 225, 232, 241, 249, 252, 255, 256] 0x19202010200000000111102000000000000010000000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

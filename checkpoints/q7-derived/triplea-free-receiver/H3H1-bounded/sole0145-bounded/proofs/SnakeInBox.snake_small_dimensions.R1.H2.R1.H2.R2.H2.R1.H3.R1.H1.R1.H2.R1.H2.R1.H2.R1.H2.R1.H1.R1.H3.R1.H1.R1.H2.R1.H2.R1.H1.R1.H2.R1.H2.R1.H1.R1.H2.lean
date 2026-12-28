import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10d1b3)) (.fork (leaf 0xc21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1521a414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a20c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1171bf)) (.fork (leaf 0xc217c2c851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e474879)) (.fork (leaf 0x1a626c4a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1e43b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622a453889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1842e855) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d45a875)) (.fork (leaf 0x18e29c47887) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc34851) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xe21b41882d)) (.fork (leaf 0x15a2a452825) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ae32463847)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb9d6c2d6)) (leaf 0x1622b4558a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 2 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21842c819) (leaf 0x121892))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x110a1f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3205c0a813)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1c619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2644a885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb3d60234)) (leaf 0x2e0580a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1842f857) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1962ac4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1d638c35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e438869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x64048)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4648a9)) (.fork (leaf 0xfa1d43685d) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xbed7623a)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21642a819) (leaf 0x120890))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1121ed)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1f43886d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb21240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822c450841)) (.fork (leaf 0x380400610bc16028020) (leaf 0x12681c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb0d5a2b2)) (leaf 0x1622a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1922a448889) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436851) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x42004)) (.fork (leaf 0x13a26c4981b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x10317b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc571238)) (leaf 0x1622bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2981b) (leaf 0x122894))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c476871)) (.fork (leaf 0x3105209411822042882) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1b635469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x14226410819)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462885)) (.fork (leaf 0xea19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e25c49817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e47b879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc1d7c23c)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 5 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x16a2cc52835)) (.fork (leaf 0xb215c24819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1e23b45686d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3a05406805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21742c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a62cc4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0x108609264))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x15229c44829) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1f43085d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444885) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1e21c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xa213424845)) (.fork (leaf 0x1ca2a452885) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xbad6e238)) (leaf 0x1da2c45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 3 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d853) (leaf 0xce595242))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1101ef)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x19a32462845)) (.fork (leaf 0xda1a432863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023fc778df)) (.fork (leaf 0x13a25442815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394718c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb55632c4)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1be1842f84f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a27446885) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1e43a865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a25446885)) (.fork (leaf 0x16e2a453827) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xde1b435863) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3)) (.fork (leaf 0x1422744d81d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc0d7a2f2)) (leaf 0x1822c454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21842c849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844c821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x400608be1782c050040)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a25449885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1842f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be35c69897)) (.fork (leaf 0x1e21c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10c17b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c458871)) (.fork (leaf 0x12e23c43883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b634c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x10613f) (leaf 0x15229c14827)) (.fork (leaf 0x16a29451885) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c44819) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8569236)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10c15f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1111d9)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x105603262))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622a4538a5) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422744681d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3785f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc3d8023c)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2cc52895)) (.fork (leaf 0xc21642b819) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1521a418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc3783f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x9211404805)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc588a1)) (.fork (leaf 0xc217c28821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1622a453829) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0x123816))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x19222443885) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e21c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ce32463847)) (.fork (leaf 0xee19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c819) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214424811) (leaf 0x11c808)) (leaf 0x15a2ac5282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b216424819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3105209411822042804) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1c43786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a624c29813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1c619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2744a885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b859) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb45612c0)) (leaf 0x1762bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1be1842f857) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422805) (leaf 0x15229444885)) (.fork (leaf 0x16e2a453887) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b63346584b)) (.fork (leaf 0x1d21c434849) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x70060)) (.fork (leaf 0x1422744d88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23a454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbfd7823a)) (leaf 0x1822c454891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 4 4 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215424819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x20230450841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1f42e81d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe21b42884d)) (.fork (leaf 0x15a29442825) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a432849) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10817b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbcd722e2)) (leaf 0x17e2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023c474871)) (.fork (leaf 0x14e23c44887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1c43784f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x19a31442845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e25c43817) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xb7567236)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10915f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15e23c4580f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1622b4548a5)) (.fork (leaf 0x1101a7) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x9a11406805)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f841)) (.fork (leaf 0xc216428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x119882)) (leaf 0x1622a452889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1922a444885) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21b434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc216428849)) (.fork (leaf 0x16a2b452885) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x13e2744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x104151) (leaf 0xbbd70238)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe16c2984b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234464851)) (.fork (leaf 0x1de1c437867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x16e25c1b817)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19231442845)) (.fork (leaf 0xd219431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023fc6f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e434859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb65652c8)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be1fc3085f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2344280d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235464899)) (.fork (leaf 0xfa1e43a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107145) (leaf 0x16a2944a885)) (.fork (leaf 0x1ce2a453827) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b632c4584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e07c)) (.fork (leaf 0x1ba2744d895) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21842c849) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x14622c42883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1f43682d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1c619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x101133) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x3a05c0a914c29044028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15626c4788b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x15229c51827) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21c434849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x43)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x11d88a)) (leaf 0x1e2304588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18e23c43883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15a2ac1682b)) (.fork (leaf 0x15a2a452885) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1422644a819) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8d6a2d2)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xc217c2e851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23d46c879)) (.fork (leaf 0x340580a012223044010) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc458123c)) (leaf 0x3643c85d0b616628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 2 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1141b3)) (.fork (leaf 0xf21842c857) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3205404805)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x118a2f)) (.fork (leaf 0xc217c2c821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c879)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d22c4548a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1842e84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15222443885) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc34831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452885) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce32463887)) (.fork (leaf 0xde19c31827) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x14226444819) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214424811) (leaf 0xba56d2d8)) (leaf 0x1622b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 2 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf216424819) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x117183) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3a06c0a813)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1aa334648c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852088))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x112a23)) (.fork (leaf 0x19a2744688b) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x130830))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf21d434865)) (.fork (leaf 0x15e2a453827) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a424829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x1422744d895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a464869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbf57723a)) (leaf 0x1e2304588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x16a2944a835)) (.fork (leaf 0xf21642a849) (leaf 0xc958b240))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1181ed)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b42682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x20230458841)) (.fork (leaf 0x380400610bc17028020) (leaf 0x12689c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb155b2b4)) (leaf 0x1d22a452829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ba1f42e84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1922a44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235c69897)) (.fork (leaf 0xe21a428831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc21742884d)) (.fork (leaf 0x1ca2b452885) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21c434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbc5712e0)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x17e2dc53897)) (.fork (leaf 0xf616c2981b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b458871)) (.fork (leaf 0x12e23c44887) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1aa34c49853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229451885) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1ca33462885)) (.fork (leaf 0xea19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11b886)) (leaf 0x1762ac5182b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11e22c4380f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f236464859)) (.fork (leaf 0xfa1d432835) (leaf 0x131832))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1422744c895)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc257d23c)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da394668ad)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a09406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc50841)) (.fork (leaf 0xc217428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x760d419813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x119802)) (leaf 0x1d22a453829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1842e81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444885) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437831) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19231c24847)) (.fork (leaf 0x15229442825) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xbb56f238)) (leaf 0x15a2944682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 3 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xba16c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x114a27)) (.fork (leaf 0x3105208c11021441004) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1aa32462885)) (.fork (leaf 0xea1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc7787f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1da394718a5)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5d642c6)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1842f81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x19a27446885) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x1ce2a453887) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61b435863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x7c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc216424819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14621c42883) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1f43684d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c629c528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x400608be1782e050040)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x110a1f)) (.fork (leaf 0x13a2644a885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229844028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x60040)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14e23c43883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10716f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10b13f) (leaf 0xe21a418829)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x19e32463847)) (.fork (leaf 0xd219c31847) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1b22644b819) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10f617268))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xb85692d0)) (leaf 0x3543a8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xc217c2e859) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23d474879)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10a175) (leaf 0x105603404))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15229c52889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xfa1c43686b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 2 3 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11221404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1a626c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023e4788e9)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfa1842e81d) (leaf 0x123896))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1111f5)) (.fork (leaf 0x1922a444887) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc28831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x16a2a452825) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19231c43847)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x11c888)) (leaf 0x1da2b45582d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xbe1742d853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x3105209411821441004) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a233464891)) (.fork (leaf 0xfe1c437867) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32462885)) (.fork (leaf 0x1c61ac31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1aa2744a885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d434859) (leaf 0x10c611420))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4d622c2)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfe1842f84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19a2744888d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x19231444885)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a424829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x73)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc057923a)) (leaf 0x1e2304588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 5, 85] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ea2d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb255d2b8)) (leaf 0x1d22c454829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15623c4688b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e21c434831) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ca2d452885) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x13a26c4581b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d2394648a9)) (.fork (leaf 0x10a17b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbd5732e4)) (leaf 0x1de2fc5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1842e85b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023c468871)) (.fork (leaf 0x18e23c44887) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1de1c43782f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1c628c31823)) (.fork (leaf 0x15a29451885) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb7d68236)) (leaf 0x1762ac4582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x12581a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a879)) (.fork (leaf 0x19e23c4580f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1ea1f43a835) (leaf 0x104e02262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1131a7) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1ba2844e88d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc357f2fc)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21842c855) (leaf 0x120810))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10e1ed)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e21c07807)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x202304588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a62cc49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb0559232)) (leaf 0x1d22c4548a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15222442809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b428831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe21a428849)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x112201)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 0 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1ee2dc59897)) (.fork (leaf 0xf617c2d853) (leaf 0x122814))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23bc74871)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43784f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc216410819)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219431825) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d662ca)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1be1842f81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2b446885) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109145) (leaf 0x1d232454889)) (.fork (leaf 0x16e29c51827) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da334658c5)) (.fork (leaf 0xf61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e88c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21842c819) (leaf 0x121812))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3043085109211421841802) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x105133) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a884)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217c2b84f) (leaf 0x124898))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19626c4788b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e3346584b)) (.fork (leaf 0xf21c434829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc3)) (.fork (leaf 0x17626c4981b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a454869)) (.fork (leaf 0xfa1ec3685d) (leaf 0x115623444))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe57523a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e25c47887) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe21bc36851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae32463887)) (.fork (leaf 0xee1bc33863) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb956b2d4)) (leaf 0x10f1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc217c2e821) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c4a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1e43b857) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc608bf)) (.fork (leaf 0x15229c52829) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x3643c85d0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c65c4171995605c60b88cac802f005c0d0c19d0343008c0d0cca7034332a40d0cc910343324c0d0c1a1034f30e40d3cc59034f02d40d3cc89034b31dc0d2cb3318f102d605a8c6e8343324c0d0cc91034330bc0d0cb291861008e0ce8023804630fa0cec19d0343068c614419d833a06860cf8c18833b066c0cec1a11811005e0ad80168337056c0cdc19d17ed056e0ad819b82da2f8a0adc19b02b705940adc19902b72f340adcbcf02b72f140adcbc702b72edc0adcba302b72e740adcb07173d005e00b815b833a056e0d0815b8046056e0d1815b833e056e647815b816a056e637815b991a056e63c815b98ee056e5fb815b9812056e60c815b9852056e61f815b98b2056e61c815b9876056e617815b9862056e613815b982e056e603815b97ea056e5f6815b97de056e0ad81a58dd62b4a05ac023016b066c05ac16d016b067405ac1a1016b067c05ac1a3016b00a405ac0b5034b045c0d2cc3d034b2f340d2cc57034b2f8c0d2cc71034b2fdc0d2cc53034b30240d2cc39034b30646144023804606960d18c2a8047008c0d2c19f1835008e0d080238046302a0d0c19d034306945fd419d833a06860b68be4833b066c0cec1a117a5066e0b2819b833a2ee20b2cbb102cb05945d94117822e317a00bc0170337068c0cdc19f0337008c0cdc1a5033705b40cdc1a1033731cc0cdcc750337317c0cdc0290337315c0cdc0b5033730f40cdcc2b0337306c0cdcc0b03372fec0cdcbe503372f4408bcbc5022f2c4c5e340b598be02d661780b5964e30c2014cc5f00533114014cb2b188d005e0148017834a005e01180178346005e0cf801782da005e0ce801798b6005e62e8017988a005e6238017816a005e5f2801797f6005e60580179836005e6158017987a005e61f8017985e005e61480179832005e604801797ee005e5f18017802e045e5dc8117979a045e08b8bc4802f2ec400bc017176502d60d080b5833a02d65e880b597a602d65e380b5977202d605a8bb28053066c014c1a30053067c014c02300530694014c16d00530684014c19d00530664014cc410053310c014cc2f005330ac014cc1b0053302c014cbf900532fec014cbed00532f94014cbd100532f4c014cbc500532eec014c029034f2e745d141a582da06960d28be682db2f6c0b6c16d17b9066e0d1819b833630b20d1cc1f0347000c610419b833e066e0cd8c1c833f303c0cfc16f1821066e011819b83363032011c1a900470694011cbfd00472ffc011cbed00472f9c011cbdb0047008c5ee419b8336067e0d48c008337067c0cdc19b17d5067e0d1819f833e2f620d1c1a70347068c5e141a7835a069e0d38bae835b3e1c0d6cf85173506a60cd81a9834a2fa20cdc19f0337066c5eb419f8346067e0cf8bc08347069c0d1c1a31759069e7c281a79f062e620d2c19b034b06845ea419b833e066e0cd8bbe833f068c0cfc19f1755068e7c181a39f022e5a0d0c19b034306745de419b833e066e0cd8ba8833f3e040cfcf7f172906760cd819d83322e9a0cdcf7f03373df45c941999efa06667bd8b90832f3d0c0cbcae71e7d002e0058e24831f002c711418d801638820c1c00b1c3d05f670e800b95ba3862004c00900172d84005417b801205ee5af800a800f0024003cb5d00150016002800796b6001a0bcc00502f32d640034177800a05de5ab800682eb00240bacb370015000e0028003964a001a000c00100072c7c0014173800205ce58e800282e300040b8cb1b000505be000816f9632000a0b6c00102db2c54001416580020596587800282c32ba40b0cadf15f5057e573815f95ba2be20aecadf02bb2ba457b415595ba05565738af482a727e4005415193ee002a0a7c9f30015052e4f7800a828f27b4005414593d2002a0a0c9e7001504e64df800a826f26ec0054135936a002a099c9ab001504964d3800a8247268c00541219312001a08fc987000d04764c18006823325fc003411192f6001a086c95b000d040e4ab800681ff254c00340f592a2001a079c947000d03c64a0800681cf24fc00340e19276001a06dc00701b724dc00240d5922a000a069c90f000503463e98002819f1c8c00540cd8e42002a065c71f0015032638d800a818f1a3c00340c58d1a001a061c68b000d03063448006817f1a1400340bd8d06001a05dc681000d02e631d8002816f18dc00140b58c66000a059c4f3001102c62778008815f13b400440ad898e0022055c4c3001102a625f8008814f12f400440a589760022051c4b90011028625b8008813f12bc004409d8956002204dc0090137129c005409988660012046c431000902262178004810f10b4002408387fa0012040c3f7000901fe1fa800480fb0fcc002407b87e2001203cc3ed000901de1ee800480eb0f6c0024073800a01ce1ec800680e30014038c3d7000d01be002806f87aa001a033c00500cf0f4c0034065800a01961e8800680b70e94000405787460002029c2630001014612f8000809f0974000404d83520022025c1a3001101260d08008808f0674004404583360022021c17b000101060bb8000807b033c002403b819a001201ac0cb000900ce06480048063031c002402f81820012015c0b50001009e0588000804b01fc000402380ee0002010c0750001005e0278000802b012c000401180860002007c0410001) (ReplayFast.packedGroup 6 0x2b62198c71306910c7e18f833186620de656d837790e22b5a1bac8b706eb22fc197414982920dd60a6815486e706e415e42df90ce226a14acad7052b0a5416f437180920dc61098371836a2b620f8c1f102bd0dbe3838ad286db1c4c1b6cad306db023c0b1436b86d60db62e58aee86d72a541b5caed06d7172456c436993b60da61208a8c86cf1254572436584820d962c08a8c805f2b44017c02f06cb00ec01b406395a2018e01780638076018e031803e86c32b5c1b0c2dd06c31fdc1b0c29515b10d7e4b9834a86b704a41adcb0302590b7616e8ad686b321bc1acc86706b32b5c1accad906b30a5416e4305860a2b621abc6490f310d4e5778353958e0d4e526835390de2b021a8cae306a30edc1a8c35307310d3e569834f8e060d3e5b4870086972764542434982c62b4a19ec739067b1fcc410433b95a60cee381833b96e21c1a19cc31106990cde28c85e6866b286419aca1502c10b6e16d8ad68667287c199ca2102c10cbe364832f8da62bca12bc75b04ad0cb6576832d8ada17aa13fc27f065b1f7c1a2432b95a20cae335832b914e1892194c3b90ab50c8613983218a1e156a18ec273063b143c124431592e60c562128ae085b30b6456b403995a200e6586803980722b42185c30b1d850c3e1858ec485ff0bfc789430b9d7a0c2e0bc8ebe85ff3c3417fc17b1e1d09c63d5827085fb116424a40ff95ae03fe43080ff8fd603fe36c80ff85ce03fe07f82fd81ea20fa14dc29b1dad0bee14d8ed885f33b9417cc46d1dcd0bde79682f78a663cba17ac55b05eb157c17ac09d05e10bce57682f3958e0bce57782f38a1e0bce2de85e685a70904169ca4d05a70b4c57742f18a4e0bc628f815e85df143c16542e990b22b62173c69705cf1aac0ae42e185c22b5a171c56d05690b4e0bc82d285272bbc149c60f05270a4c171c52702bd053636d814d829a2b6216acadb05ab1c4c44b42d388c20ffa168c56505a32cec2af42cf94820b362f18aec85972b1c165caed05972bbc164c5bf0bcd0b1e57282c78776124a162c415058b10240aa42c388362b82110c22105872a14161c1350587273c0b042a588220a96202815485432b6c150cac7054321bc44e429f89f6179a097c973025f25c4097429d8bca2bb20f3c76903cf079c56b429b9da20a6e0028ed2845f1ecc117429986320d3214bcadb052f064c1a242938c1e0a4e058861285232634148c98f02b909e655f8aee84e31e9c0b0426b81c609ae350826b8d3a09ae0b18267811e2b42132ca8904cb2e24542426392e2098e4ba826395c209861e0848e84b3001c12cca0304b102ae055815e84bf19ac480425d92d609764b1815c84b7018c12dc64f15a1096645989b2815f02bc12cc0b30ac5095e3b3816084ab272c12ac9d502c1093e186824f864e06da123c50f048f09bc2ad42458c5a2b42121c3c915c9090652b8241949e090656b82418b2a2bba11fc0df056908f602f823b81ca049a11cc5c104732a54577423784a208d610982358436057a119c61515dd08be3dc822f842e08be0b0822f82f6057a116c40f045b100c0aa42278c262bba112c89715b508865458221970e2a2210fcf791f1100060008e9c842b000474d421180023a620b9c1731ac108160b98d5e83ff05cc6ae41fd82e6356a0fdc1731ab1005e00b8cf0822b045466e41f5822a336a0f9c11519b107ae08a8cd682e305c465b41e982e232d20f2c1711965078e0b88cb08047008c65241e18046328a0adc15b190d076e0ad8c8482b3056462841d982b2313a074c0e91869075e0748c328347068c61241d18346308a0cfc19f1829073e0cf8c1282af055c6024097812e2fca0e6c09717e105b60b68be0838b05b45ef416582ca2eda0e0c165176906660cc8ba4837f06645d141bd9ef62e3a0ddcae90ffd06de44e8ada807f00fc56841b58fd606d63fb81b185be2b5a0d6c3c1035b143c0d6c2730ab506a65268a8680f3123c03cc079092506763ae819d8eda05820cdc525033714b40af40019d2600060008e9482e7354c0b9c1731aa902d62488ae48047056c011cc8b0047008c05a415b82b2056e0cd815a8047066c011c02318b10566074815982b230da0cdc1590337067461d40e9985e03a661880e381c603a656980e98d5203a60748ad082b731540adcc6b02b731b40adc029189d05660ac815b8346309a0acc15902b7067c60b415982ae05660cd8c0682af025c0abc15b17e9025e5f6809797de024e04b809395a6024e336809381262b4200bc115002f005c66f411599a204560ba8cd2802f005c08ac023022b067408acccd022b32ec08ac1a7022b055c08acc6f022b315c08acc59022b311408acc39022b0454617415782e2055e00b815782b6055e0cd8157833e055e0ce81578346055e6668157834e055e6678157996e055e0d081579946055e644815782b2055e5fa8157980e055e0ab81a9982e06a66138c3a834f32f40d3ccbb034f2cc462f41a1997a068665d81a19922068659a8c9282af056c0abc19b02af067c0abc1a302af32f40abccbb02af32240abcc8b02af31dc0abcc7902af31ac0abcc5502af05640abcbf502af301c0abcc1702af309c0abcc3702af30bc0abcc3102af055c0d0c6e315a5056663c815998ee056665e8159997605665f6815997de05660ac81a18dca2b4a00bc171002f)) (q (ReplayFast.packedGroup 6 0x2b8a24cc8d915c1001e00389b2868b0d1456d449789322b92249c5eb15d912463808ad289171bf456944898c562b4203cc07915c905a60b48ad2890f123c572416f82de19f223fc8d115c108be4678ae0819f053c0674223844608ba23ec28708fb1fec56b447b838e092223cc24d08f3092423cc21b08f3084c23cc09f02bd11de1dd855a88eb28f423ac9cf151911ce07c847381ae04b2238c90115c50dae072836b80c2049a11cc36b047308e456c413781ee04de0838154823305dc4a540cf826e033a062c6fd018b0dbc062c0e1018b0464062446f95ca11b61dd848e88d31eac234ca010f9d0d5e2b2835785a20d5e1e5835682cb05945e543fd87fa35a222ac3fd1ad5114e6dc8dbc88a336e46df444f9bc23792226cde11bcd0fee1fd8df488970fec6fb444987fa35b2223c3fd1add11166dc8dc0888736e46e144419b72371221fcde11bd110f66f08dea887737846f6443987f637e221bc3fb1bf50fe61fc8eb8886b0fe475d44339db63b82218cedb1dc50fde1fb8f0a87eb0fd478d43f387e63c8a217c3fd1ae110b61fd8dfc87e30fc47b24023804633ba1dbc3b71e950f6e1ed8f52802f005c68441c395b2070e52481c390ce070e0b081c38f56215a0d7c1af0387070c0af442b812a10ae28c8248885315dc214c56d1509109e15a842785c6109e2bb8a84884b03bc15c44218e862b4220ec42115c910663a384198e861066133831c882f193420bc655082f2b4420bc0dd024d03263cd80c981921e6220ac9db082b1f9c3cc441385822b5a1cfcad3073f024c1cfc66f073d103e546840b949a2bba204c0eb02a90316062815c880f276c203c9e50ab505fe0bf8407825a101e020834c86270c34189c313080f2bbc203cad7080f293455f40cf819e0582201cae50807064c247426195ca09860c5826087ff1d0c1ffc73b07ff1d1c1ffcad107ff023c125435195de0d462df8ad8817f02fc1744185830a0d4606f8126863703640aa41e18d9e078636c815c837f1d2412c41a78512069e0d982ba8343024c0d0c669034319c40d0c35115a1066618d819990fa2b5a0b8c49315c905b62de861282871254572411b95a6046e1ce811b82d2045e0a18154822b192408ac64f022b193408acae1022b037c08ac187022b106c0934097856a025e15d809781ae025e1c78097871a2bba014c02918cd005e00b8023822a008e08b802382b2008e07480238346008e0cf802382ae008e04b802382da008e0b280239796008e5e280238046046e664811b9976046e0ec811b8236311208bc11702e3056c0b8c02302e333240b8c1a718cd045e01181179996045e0f481179992045e0d08c9e8053045c014c02902e307646344117822e05c60b28171979605c60b68171812e05c60ab8171833e05c60d1817181d205c60148c4a82cb05940b8c19902e306f40b8cb8d02e32e2c0b8c1bf02e32e740b8cb01173d008e0b88023804607860ed81e198f2078663b81e183c20ffe64883ff9666324a1fecd6307fb09d46b243fb87f60ff656c83fd87fa0ffe56d83ff9be20ffe1898dee87f70fec1ffcaef07ff37c41ffc87b1bdd0ff66f883fd86ee37ba1fdcdf107f70c7c6f743f99d660fe60bb8eb487ef3c141fbc0071e0d0fd678b83f587963c521f9cf1d07e7002478f43f187e20fce56c83f395da0fce7b083f384723d7a1f8cf6107e30dac7af43b7876e2bb21f7c28105710fb60af83ed85e20fb6266855c87270bc411941678aee178a0b1c55b02c709440b1c55f02c7027c0b1c1b3072501de569807782ce01de0b18077964601de2478077892601de03c807780ee0fa6046815487cf09041f3ca4d044d0f9671383e5915238a21f1ce3b07c738f41f1c8c707c722ec57940fb81f60f8e0808af084ff09fc1f1c7df15b501c6039807180e20f8e033813e87c320fc56b43dd95b20f7643083dc87bf3dc47b943dd8fd60ba21edcf4d07b709047a743b79e8a0ede2bb8f46868f2bbc1a3c353068f0edc1a3cadb068f21f41a34307860e2b621ecc03d02a90efe06f83be87af145c0af43d5856a0f5615e83d58aea0f56142815487a709bc1e9c1b904a10f4613983cf8a1e09421dbc3b715dd02862af80a18142156a1e6ccf3079b1da467a43cb89ca0f2e4f18ae087872b8c1e1c90507872e0448143bf80d2049a1dec62515a10ee618883b9861a0ee618983b995de0ee656b83b7949a0eba1d9c241075d0ec60b68096874b2b4c1d2c08f07490ebe5608aee875b1064247437385020dca1d5ce27075722d4714413f95a604fe09f83aa87472b4c1d1c40d07470e8c1d5c155075703640b443a995da0ea628785e6874f03641d3c0ef0719094e12582539682094a1d2c0ed06910e8e20083a3881a04fa13ac27507471fa456d43a1957a2bba1cfc349073f03b4568439d95a60e7606c839d827a05a21bccae506f32bb41bcc5e706f317fc249437786f20dda1cdcaed0bc50e6639e83978c9a1e621cac55f072b156c1cac0b1072702840af439193ca0e464ed8562871f219c1c7c86f071f2b641c7c28115ad0e3622c838d88c205521c5c577071716a4132438981ae0ae21c3c653070f27843cc413f827604fe09f8154870b2b5c1c2c86110810c0e56c830386060e1601e8306870707741c1c1d502bd0dfe504837d8bce2bb21bdc28105750de6193837990d2) (ReplayFast.packedGroup 6 0x9ae04a8259877a09664538ae283872b940e1c4e703870f040e1c08903870d5c0e1c487038701e40e1c5f9038710340e1caef038705540e1cac7038709940e1c39d03872a2c0e1c9d50385040e57281038e26040e5698103859e040e27a810395b2040e06e81038e32040e11c810384d6040e1d281039042040e568810388fa040e3f981038fea040e3f58103898a040e565810389d6040e19881038372040e570810389ce040e1b6810395de040e433810389c2040e13681038856040e571810384b2040e19a81038742040e1d78103820613c64c984f182ba13c64b784f193b62a121b6cad706db16ec1b6c3a706db17fc1b6c5f306db13c41b644c595a2131657284c58e26131656984c58e32131613184c5898a13ce57084f389ce13ce1e084f389fa13ce1ab84f3879613ce2fc84f384ca2bba262cad1098b0e1c262c64b098b06e4262c26f098b1314279c4f3049113f657284fd8e3213f627384fd878213f60d684fd86ae13e627084f78bf22bba27ac71309eb0b3c27ac2cb09eb1c6427ac5c709eb2b9427ac26309eb13b427aca8509eb278457044f381260ef2076cad101db023c076433192e20d2a076c33101d913c62b984f1870606c2277c3c115c113b657284ed878213b61d1848689b3265426c44eb8c9210521b6c1b9057d096651e8259939e096206ec71301bb2b4c06ec74301bb2b4406ec0dd06d913a6206815489cf2b94273c36709cf2d340b844e58be213962fd82dc89c3219c26fcac7036d0b5e01e82d780620b5a26dc5f90abd0eb656c83ad84720eb61a883ac89b3264c0ae44c7898e2b9226acae509ab0f0403b44d195b2134611184aa85530aa40d844cf9cd6133e4728e68889b3934226ce49089b112c22644c7871a0d9a262c26f098b0924262c42b098b023c262cae3098b2b44262c8a7098b2b84262c3c1098b138c2ad444d9cc2113672e844d9cee1136739844d887a113621d844d9d4e1136752844d889a131622084c59df207fa1a8c86106a321bc1a8420b8416057a125c09304971f2c12544c38b76130e2e2849b95de126e4338ad888ab157c22ac5f902e10eb63f584aa82232b94088c3c10759038623880e189360386070811182220572229c5bf15dd11467168e3e839b38b47224183839a060a0bec1cd02f90f6e6c583da8763362c1d8415782ae35e2227cd0f1a510bee6878d2e83d7339c67c419f99ce33fa0acc15903d5059617d81ea82b305640cf40e982ca03a20ecc16503b100a60b2802887e305941f8419f82ca067a0acc16502b1056e54c8800805300a40ad43f1805232020ecc1d907e103a60748c7c87e303a4641415981d20562102c3f11ed5065e799819683ff081479541fd83fe07f2226c1ff1ddd000673e8000887f39f421f444b9cf610fa224ce511cc910e67288e668017002c71b43fb887238da0fdc3fb03f510c61fd843087f30fe421844479b06366a187cd831b3905ce69c817285ff34e41874017802e34820f4c0171a3d076e0ed81e882b7056c17f40e981d2318a222cf6f1ee506f65ce81bc88872e7c0de429b973e0a6a0fec1fd1de111060fe8eea81d303a4625402981d200a21f8cf5b07e1065e79d8196840b3bf410241ff9d5607fa000ce91000110fe7478000842b3a3410a443d9d160852108ce89042110ee74382108017385c00544399c2a002a0c7ce13031d10de708818e831b383c0c644359c1a06320c1ce0b030510ce704818282fb38140be41fb9bbe07ea218cddd03f5075e6ed81d6885f37640eb41d19bae0742216cdd503a1073e6e981ce87fb37440e741cd9b9a07321fdcdb708810fe66da844087ef36cc22143f59b62110a1f9cdad08890f6e6d58450876f36a422843b19b4a114a0b9cd4f02e50c3e6a88172838b352c0e241c19a920702185cd470381068e6a181a282af34fc0ab41f5998e07d20f9ccc503e507ae66081ea83d332840f442ff993e07a20f2cc9d03c9078e64d81e4833f067c0f142fb992e078a0cfcc99033f067c63d4159833e31fa014c159005107660ec8028833f31840cfc19f189105960b283b0843f3ddc10f41bd971606f214dcb8d0379065e1ed8197832e0eda102c3f3040b0fd4102c2ff040b3c0c1fb41ff83fe10c20fec1fd086507fe0ff82fa83fb07f414d41ff83fe3b3a0fec1fd1d9907fe0ff830e83fb07f418541ff9d6210d20feceaf07f107ee21d842c83af10f421b41d1887e10e20e7c44d0895073622783fa82e705cc21741c5840a111a0e0c1ff0891068e0fe845482af07ec1fe40e982ae03a20cfc19f03ad055e0ab81a2833f07040e8415782ae067a0e0c1cf0383300c0e0c1cd03832f240e241bd838206f60de8ba0898315dc576429f8b760a7a1d1c401074501de03b8ae486db1c641b643318e320cc2247c48f15c912fe1318ae4873f19c41cf44198e761062189c3110625105e329841687d7178c57642df85be2b6a1c5c3cb07150d661bb835882ef05dc1f544bd891e2b9225dc89d15b500e601c803e85fb0bf4572430986122b620d5c17503550b5e16b8ad68973183c57744b790ba2b6225ac89b15b512ce44f8ada8963215456c44af90ae2b6201bc03715a112b641e8ad68957216c56c44a990862b5a253c84115ad129637f8ad28947242457144a191a62b8224fc61115dd0c061808ad8893b185c577449b920e))) (q (q (ReplayFast.packedGroup 6 0x2b6c1c2c19307090e8614383a185020ba21cec12d073b0de41cec35f15c10e1656d838584e60d121bcc12d06f32c44098436d81ca0db60e382bc86c31b741b0c6d102b90d663cf835996ca1e6a144cad905130a241acc213060d030625680c18182129a1abc197040906ee56c81bb851a06ea1aace2706ab0d54714421d9a4a087610e8d2286872784277429581ca2b42067cad7019f2b64067c3ad019f1fac067c0cf070906d60da8295852a2b6219ec27b06990cce3dc83338f66058216bc27306990b3e0928a84856f0d8415bc35904fb0c7c57742678bb6158a116c343044907c656981f183c20dba0f3cad303cf078419d41df89c6077e1e08246835f1a740d7c6a1035f099c56941a98782028209fce6b027f39a409fc0d5027f237c579411399ea044e0ef8cf2821f044c087c10f02a904460f381f081db05d419940dd93c20376277840681b328f406cc9d51509035673580d591d639a2056c2dd015b02b41704045808a07c2058caef01632b2c058ca4d01630d4c058ca2d151900ee38c803b95ca00ee01d80b1959602c64ed80b18162035613184288163143c16640778a360b32038ca4d07c100ee38c803b95ca00ee389803b807601c6088807195c201c606e80718ada01c61318071835201c64f08071822201c6572807195a601c60e58071874a01c6568807180ee01c61e48071877601c203bc22d00ef036415a4071867a2b8a01dc50f007706a401dc03b00e31e44038407581aa2bca038c07500e32b94038c3bb00e32b8c038c3c900e31c4c038c71900e300ec038c07100ef2b8403bc26300ef0e9403bcad100ef278419e4075807601d606e80758e2601d656980758e3201d6243807582e201d603c807585a201d604480758bf201d65778075958e01d6058807584f601d60db807589c201d61c7807595b201d609f807580ea1092038cae500e3139c038c3c100e3138c038c08900e3156c038c27d059d00ee38c803b95ca00ee131803b835200ee01d8071911e01c63c7807188520b3201dc71900772b9401dc7130077098c01dc03b00e32b84038c65300e32784038c07100ef0f2403bc3bb00ef08bc03bcae300ef229c03bc3a515a101c601d807195c201c64f080718ca601c63cd807195ca01c638c80718e2601c6569807180ee01c60b88071811201c603c807184c601c6570807193c201c611c8071811601c60428071859a01c62bb80718aea01c62148071951201c6132807182aa01c609f8071911201c6120807195de01c606c8071873a01c6174807188aa01c61bc807188d601c6233807182d201c6415807184d201c6578807181da0b5a01dc71900772b9401dc71300772b4c01dc1af0077037401dc0d9007705a401dc03b00e300f4038c071056f2b6415bc3c1056f135415bc4e7056f098c15bc1a9056f072c15bc3a5056f0adc1abcad106af15cc1abc64906af0d5c1b6c3cb06db132c1b6c38b06db1e6c1b6caef06db16ec1b6c45506db057c1b6c22b06db079c0d5435787820d5e2b28357835a13e20d4c50f03510cf6570833d8c960cf6453822e835306a419ec56d059908b6572822d890e08b60b8822d811208b20d4c71903531c4c0d4c1a9067b0e94568433585060af2167cae5059f139c167c3c1059f121c167c2d1059f0cd427b41a98a1e06a20d7cae5035f139c0d7c3c1035f02240d7c487035f01e427441a98e3206a657281a984c606a606e81a9859e06a619e81a9911e06a613e81a9816206a61e481a9877606a61e081a995c606a657081a9914e06a632581a993c208ba058cae50163098c058c2d10163156c058c0a101631154058c0b103530f2c0d4c4d7035306bc0d4c15f03532bbc0d4c429035306a41abcad706af0a0c15d433d867a0d5e572835787820d5e38c835784c60d5e1e4835795c20d5e325835787760d5e5718357914e0d5e4f0822e867b0b3c19ec719067b2b9419ec713067b098c19ec357067b121c19ec171067b17e419ec089067b2bbc19ecac7067b0cd419ecae1067b0b3419ec9e108510cd6271833587460cd62ad833595b20cd613d84e0859f1c64167cae5059f098c167c649059f0b3c19ac88f066b1fa419ac335067b0f2419ec3bb067b0f0419ecae3067b2b8419ec8a7067b27841174335880e0cd621482cc859f1924167c713059f1c64167c387059f1e64167cae1059f0f2c167c4e7059f0224167c4ed059f13f456c426b949a2b5a12cc351036d037628780dc84431324110c4d302bd07be79781ef86663cb206ec0dd03df15b416641c38126070e04a81c3811e0962076c1ef15ad037606e80ed8fce03b2081c16102071fcc081c7a7095503b657280ed859e03b606e80ed911e03b638c80ed84c603b654280ed879603b613a80ed8ab603b61e080ed93c22b8206ec71301bb2b4c06ec0ed01bb13d406ecad901bb1c4c06ec2cf01bb0374081c6a10207070c081c33d02071c64081cacb0207040c110c33104432b84110cae504432b4c110c26304431354110c22104d7024c135c09504d711a457141c38e26070e38c81c3838609ae1d28ad0826b2a1409ac1351515070e38c81c395ca070e38981c384c6070e08181c3859e070e27a81c395b2070e06e81c38472070e35081c3867a070e0e1826b95c209ae166826b856609ae1a4826b812609ae325826b8d4209ae569826b874a) (ReplayFast.packedGroup 6 0x10a4067ca8b019f04d4067c3cb019f2934067c161019f158c067caef019f05d417840af95ae02be0dc80af84a202be0cc80af815e033e18880cf95b2033e09980cf8956033e11180cf8ae6033e26b80cf8926033e2fd8562815f2b5c057c1b9015f2bbc057c353015f2934057ca8b015f15dc057c4f9015f0afc057c493015f0b94067405b862a016e0bf805b824e016e572805b80b2016e0918af0804b0d34012c511004b06e4012c251004b013c012c249004b022c012c0df004b0494012c2cf004b009402dc239075100961a68025861a009614c802595de009606f8025837200961248025811600961288025809e00960928025862e00960cc802587d6009656c802583720096124802581160096128802581be00962bb80258ae600961c580259516009611180258ab600962b18025815e00961208025949a0096255802580b600961c18025850e009601282da826711f4099c7eb057904961a68125862e049618a8125825a04965728125804a048e1da8402820b09c425540cb951a032e5c18a8a818302a40d8405395da014e02980c18a22030606080cb81ba2b92060c511018309fc060c0df01830304065c13301971e64065c25b0197049c065c2cd01970c5421440c1869a030628880c18182032e56b80cb8196041621482cc81971444065c27f01970c54065c23b0197095c065c0cb0375030628880c184fe030606f80c18182041618a810588520b32060c12d0183049c060c2c10183096c060c5370f31014e5768053868a014e06f80538a3a014e0ce805395a2014e02980c193b603060608105824a0416099810582b61052060c0df01832bb4060c05301830d14060c34d01830414060c9db01831f9c060c51d01830674060cad101830304091c45515ad04160cc8105828204160a38105828a04164fe8105877214ca060caed0183014c060c9db0a71014e57680538a3a014e02980c18246030609280c181820416082825584aa0d1e21483ea84ab0b5c12ac31503770df40ddc5ff06cd041656b810595de04165268105951a04162b683ea8183048c060c51d0183037c060c3eb018315d4060c42901830c54060c12d01830df4060c137018302241b3405395da014e16b80538332014e28e805381be014e02980c18532030618880c195ae030656c80c1818204161c881058bf6041629381058a3e041608281bb828e06ee0a281bb892606ee25581bb8ae606ee3f581bb88fa06ee17881bb83660af2082c255020b05d4082c15f020b15cc2f740c195da030616b80c180a6030618880c195b2030614c80c195ae03060cc80c181be03060608105828e04160a28105895604163f5810588fa041629b8105857204162b681058aee04162148105951a041618a81059056041627f812681832bb4060c51d01830674060cad10183014c060c29901830304082c42907d5030656b80c184ae030616b80c18332030606f80c1862a030609380c184b6030606081058f3a0416535810482b7096c0adc42302b711a40934105883204160e581058e660416171810589c60582029c2d700a70664029c51d00a7037c029caef00a7056c029c9e100a70e44029c40700a72b84029c053020b016c082c379020b0f14082c041020b0094082cad7020b2934082c0cb020b095c082c255020b12b4082c4a7020b04140ddc7f903772bc40ddcad9037702140ddc21904990096080802595e200960428025849a0096012816a82b72bbc0adc2d702b706640adc51d02b706740adcad102b7037c0adc53902b72b5c0adca4d02b7032c0adc0c102b7096c0adc42302b7049c0adc315150d032e0a080cb828a0d1a060cad701831474060c0df01832834060c2570183283c060c4a701830304065c79d0197056c065c0cb037710640ddc537037711f40dd45398a3a14e606f853987d614e62ba8539885214e618a8539825a14e61be8539826e14e604483668a6712bc299cae30a6514de20c853783960af20ccc31f03310b3e09182ce8a6b19341174533812a13ca296c57502a914ae18a852b86ce14ae096852b811204da294c7990a5304cc22a4525818609120e4c1c90a4b06cc17845238cd6148e23d8ad083372b4c0cdc66b033514860cb85219e5e14860768f2c8337103424540ed81da066a28dc21b060d145e71e8517969638ea285ce270a170d8c714450981ae142615e8509806a04b214ac25b052b193414ac295024d141e63c85078db631da282cd250a0b088c6914109988a04260848c468a0339ac280cb511cd113fe12d879c837f27440df44fd9c4e13f64568e2889f306e415a410382062b6227bc4f305d113d6059815e89e70d24279cb3302d5108e326842384b6108e57084238846049a210c25b08430184210c4210f3113c6049848a89db04dc09644eb95ae13ae09b84eb85ba13ae2c9815482931b740a4419d811e11ea004c19d0013002408844e9826e2b5a0a4c14909d31b44274c17902b9138e5298a8c8653138c19444e191560462085c10b02a9135618a84d5883613562628a8689a7052418244c593c22b820ccc19915dd0ebe3b883ae88d30c54542445584ae0d62215c8ad045d10963268ae0881b1a54206c6a702b901fe03f82dc84770d6411dc79b04772b4411dc25b04750f2677283c99dce0f2622e83c988ca05521d7c76f02c10e8e20d83be870b)) (q (ReplayFast.packedGroup 6 0x10ec09e451f8796147e4ed81ac8a3b029c0af44439cb2110e72d84438886395228ac41f0a2b1074132451190ce089a286cadb0a1b1f9c286cacb0975142e37182e881eb03d4546450595c214164528505947a141624c8505821a2a22280cad10a031a9427fc64d06550f9612a83e587ca2b8a27ec1e109fb079c27ec49109fb263417344f585e213d629384f5846e06ca26cc34315c912be56d84af90c212d2256c9e11509089e5778227863e089a253c86f096911f66b9847d834a35d2232cad708cb04dc232c28508cb04b4232c45105b901ee093807b80f604c222ecad708bb0a0423b4451848211462d28a8a8887394c221c51708a108562338af0827b3a940fe40bf817602fa08bc13d022d084610a821183fa0846752821188760846108844384fe39ba13cc27908871194221407180e22b5a221c45d08871364221c00302a901fe040807e84bf2b8c12fc8a704bd0b16018815485372b9414dc3c10537106c24340b7845e02de05b849884db09b41a2414d826e05361628128803b096c094401b95de006e568801b80360076221801d853600761c6801d803a0a4a087c3f1021f0764087c14d021d07b60f68af0829b31e40a6c14d18ed006e568801b8886006e00d829a877331141dcc0f9188d07ce0f983b888ef04dc16e40b3845e02ce059836386c62b421e2cdc9078b214c6e341ff9a4a07fe3d68d2283fb3a9c0fec1fd03ff0f140ff444d85160af2220c441089b1134572446d95ca11b6326846d95c211b620d84bc88d3064c572444d88b205c2220cae508830a94243442b850606c212ac50b04ab095456841ff9df207fa1d7ccf5075f0ebc67942f78a320b320cbcf37032f0bdc0cb4423822233ca0e1c08f03872b440e1c743038510661c680b488070a14201c38d05250f5e2af82ff8bf20df2135c50307ad098e14884908157012405541778aea05da12bc50d08ed07d61e581f58b522a120b9c26302e709ac2264017802e05ca074c01705fd01b603680e883b301b40ec419f84ae067a0acc06d02b100a601481f487e301b41f841fd84d607f20f5c25703d507fe13181fe878b09ac22043b984ae33aa1d1c25719d9008e0118d0687271d0c20a424f863e093e577824f90de093e433824f95ae093e1278ad887232b841c8c8a70a690e2e124838b84a20e2e010838b809e2bc21bfc25b06ff017c3cd419d833a2bb2119c24104672934119435d91c60d7646d8af286ab1f9c45040b395c202ce326842a815702cc055435380b62b821a3c2f100b50cd635283358e862082194cad9065312bc194cb7b09610c5e04983178ce20922107c527041f13342b1420b841e082a172ce6b05cb23a473442cf95de0b3e25c82cf893e0b3e051828d8b76057a143cae1050f00fc143c037050f01ac0f4c8a9045d076e4518118834b0a340d2c47d15b1005e011801783d2005e6858017802e069667981a5967233d2014c06d005300a40d2cc93034b32440d2c1a503b509fe73f827f8a023a02135cec704d7107476442639e4e098e0ad8f248047008c12bcce104af072c671406d978e01b6036825795c2095e32a8bc480db2f1c036c06d1789005e682801683b70fc40ed425586aa095627e8ae0833b15b41664175843a05d62828ad882830a140a0410f988a043e0878c46822b0454568402584e600920b1caed02c708e4249415b8a222bb20a2ce27028b0d74714414181ee0b72092c5ab1509048e09381238262048e03d8123806a0552082c39315dd040e0d98334817b122405ec0bd0779033e57280cf883a11b2061c0a1018713d42af4025804a030e57280c38a2a030e57680c387d6030e06e8428815f157c057c51f02c5022e1998250804b2b9401240778782156a012c02504c5016e2af805b969e158a029c0c300a7031c174402595da00962888025804a014e2b682cc804b0094029c34d00a72bb4029c05300b7016c03bca0700ef2b8c03bc07701170dfc045c577011715d4045c08b015f0d2c057cae1015f0e8c572408b81be022e18a808b825a022e1df808b86ce022e570808b8bfe022e044808b93b2022e577808b826e022e1358a8c80b72bb402dc51100b70fac02dcaed00b7144402dc05b011708e41be405b80a6016e576805b8a22016e06f805b804a016e02d808b8aee022e09a808b9516022e214808b8ae6022e167808b869a022e0cc808b811602be05780cf95de033e14c80cf8622033e56b80cf95b2033e0998104815f0f2c057c563015f0664057ca4d015f03b4057cad7015f0ee4057cad9015f09c4057c4ab015f0a1c057c2bd015f040c057ca01015f2b8c057c3290989022e0dc805280b70d3402dc0df00b70c5402dc12d00b70efc02dcae100b70fac02dcb8300b70df402dc1bb00b70d9c02dc57700b715d402dca8d00b72bbc02dc08900b704dc135402595da0096288802580a60096012805b869a016e0dc805b84a2016e027805b8492016e042805b8116016e06f805b80b602be18a80af82fe02be09380af80b202be57880af86ce02be02b840280b7276c02dc42907d5009657680258a2200960298025868a0096012805b8ada0b32012c34d004b1444012c1b9004b0944012c04f004b0924012c085004b022c012c0df004b009402dcad700b7016c057c2cf015f02bc067c239019f0514067c493019f15dc067c573019f) (q (ReplayFast.packedGroup 6 0x1e2bb800785be001e54480078482001e563800795de001e56580078aea001e2b980078b76001e00381f795ae07de18481f7863207de2fd81f7863e07de25981f784ce07de0c481f7807607de0fb8271874604c2003c5bf000f2b64003c50f000f2b94003c3ad000f294c003c7c7000f09c4003c007062b0c54193c3c1064f0eec193cae1064f2294571431595ca0c562af83158bf20c560b88315965e125a184cad7061306c4184c383061304443cf42df93c20b7e57082df80d20b7e57282df86860b7e1e582df95960b7e28782df85be159201fc03f06132c1401b42df95ca0b7e56382df95de0b7e1be82df8bf20b7e27382df965e125a162c189058b064c112427d8d8a0c22034c069075108b6577822d90c208b618f822d844e08b60458304823705a408dc08b06cd03b64e584e281b311cc08540c184ea03063ef83ce81632b94058c3c10163106c243408b811a022e04082c480d301a4045c1890117022c058c351016311a425a408b811602c657080b18ada02c603480b181b202c615580b18aea02c62bb80b195ae02c60c480b193c202c623480b1951a02c625a80b1848202c60538476811709f4045c56d011701a4045c189011715dc045c57301170ac4045c2ab011708e4045c5db01170364045c22d0117022c058c0b101830c9c060c7e70183016c060c0ed0183219c060c7df01832b64060c2510183030411a40ed8fbe03b612880ed815603b60d880ed848203b61d980ed951a03b64ea80ec816308e4058c35101632934058c8a101632a34058c0b102370f2c08dc07715c9022e13e808b8ada022e034808b845a022e0c4808b8bb6022e158808b8aee022e2df808b8236022e2fe808b95b2022e1a8808b949a022e1d6808b80b6022e450808b88ea022e546808b8fc6022e4e2808a84fb01a413ec22d04fb062413ec5db04fb0ac413ec57304fb2bbc13ec5bf04fb046c13ec35104fb0eb413ec8a1049f1f9c127c7df049f016c127c251049f085c178422d831208b613a822c82372b5c08dc5bd023715b408dc0690237036408dc5db02370aac08dc575023715dc08dc11b049f016c127c369049f04dc16e411b95ae046e2de811b8556046e2ba811b826e139206cc53d01b30b7c13e406980d20366570829a80d315b4034c57700d312b4034c97100d31074034c06901b315b406cc0d902370cfc08dc5db023715d408dc2b3023715dc08dc12d0237046c127cad7049f14cc09b411b8236093e0fa824f8a8a093e2b181358bf62bba08dcb83023706ec20740698bb601a62b680698aea01a615980698aee01a6034811b95c2046e1af811b8662046e1ce811b8a66046e09b811b82362b5a034c0d900d30acc034c13500d301a4127c03b049f1f9c127c24f114104d62b681358aee04d618a813593b62a12034c12700d30dac034c069026b096c09ac39315a1046e11c811b86be046e1a5811b93b2046e1b3811b951a046e040811b949a046e0aa811b95de046e001811b8062046e2df811b84ba046e0b4811b95b2046e36c83dc81b3153406cc5db01b315b406cc2ab01b30ac406cc57501b30acc06cc57701b3114406cc35101b3046c06cc13501b3151406cc0d907a32bbc1e8c5bf07a32b641e8c3ad07a309c41e8c33307a309441e8c3d108cb09d40db411b8472046e232811b8b7e046e56c811b87ba046e18a811b8536046e2a4811b95c2046e08d84eb92d613ae4b181e088cb2bbc232ca4d08cb2a34232cb8308cb0a6c570445195ae1146232845195de114622884eb826e13ae04484eb95ca13ae0a184eb82e213ae26c851488a304b4228c2dd08a30c54228446595ae11962de846589d6119609b8465861211922a6c56d0a9b0aac2a6c5750a9b15dc2a6c03b0a9b15342a7c3510a9f029c2a7c4bf0a951536450854d896a153613a834c8a972a2c2a5c2410a851526572854988c20d9a2a2ca4d0a8b2b1c545454395ae150e09b82dc86832b641a0caef068316fc1a0c28902090c9e112832785ae0c9e0c98ae4832b0654193c73b05790b7e1a082df83120b7e56382df85be0c9e29e832795b20c9e43e8327864e2b5a19fc33f0a8709d42a1c24f036d150619f854184ea15061128541896615065bf827c877f258c1dfc969077f259c1dfc3bf15c114f60c4853d868212d2060c0ab018114ee3f3853b882a14ee4ed853b8e9214ee00483588a732954543449395ca124e20e8493830e121a184c315025909b61368ada860f0d442494099860e026604c830883ef2b5c0fbc49b03ef04dc0fbc1f705b514de72a85378a2e394a22dcaed08b71464166445788b6115e22b8af0862f09d418bc3170a6f19ac29bc1c715a1114e11c845395b6114e150845388a60f7224dc131093703ac24dc0d7093704dc24dc2a50251029e2de80a78b8e126a025c0a70097012c0af4131824e04c6098853781ee0a9229ac921065d0fae26083eb95da0fae28783ea8a3f147c57044c58a322b8a03dc13100f701ec162405f80c2017e262805f80be0e8e12d8798851b12e4146c49f051b16441464023804634720e9c0231a3500a601483a2832b1d540cacad103a506260c4819595a6065638b8195832a2b6a062c0c515a50a563298294884301a421041f5898207d2125c1cb049504663558119947e04621a3c273068f143c1a3453386fa14ce0448366827b) (ReplayFast.packedGroup 6 0x2ee21080bb824e02ee09580bb832602ee0a984b281570944055c2370157085c055cad901571fac055c86101572084055c0ff096d02864b880a18156028657080a187820282030c06900c32b1c030caef00c3143c030c10500c32b4c030c00700c315d4030c2b300c315dc030c13700c31074030c2cb00c30df4030cad900c308e4030c35100c31fac030c2e900c32084030c33500c302ec030c6d900c31a74030cad100c30974030c12b00c3018457041058b7a0df2055cad3015725c4055c96701571a74055cae101572084055c1a10189026e20e809b94fe026e563809b95de026e565809b95ae026e082809b835e026e060809b8fbe026e124809b85e6026e0da809b813602ae0d880ab815604c20dac093036b2b4c0dac325036b2b640dac1b5038703c40e1c6a503871a740e1cad1038702440e1c13703872b8c0e1c12b038713f40e1c0610387258c57041b5812606d641081b5818a06d61be81b592c606d62fd8352835f2b5c0d7caef035f06bc0dac31f036b0c6425941af81360c22082cad7020b2b1c082caef020b1cec082c251020b0bcc082c10d020b0c7c082c13705b901ee034807b855601ee2ba807b8a8201ee03d810595ae041616e810585e604da04dcaef0137026c082c5bb0209054e1a8822c80f709d403dc50f00f70df403dc35100f709cc259400780f6001e2b680078aee001e16f80078a1e001e003815380d2054e15581538562054e2ba81538ae6054a0a8c151096d054e13a81539512054e120815395ca054e563815395de054e165815386fa054e2de815384e6054e0a981af95ae06be0d781b5831206d601d81b5893606d610181b584b606d609b81b58f3206d63cd81b585b606d63a28008835f15042a141538472054e56c815394a6054e1d6815386a2054e3f5815388a6054e25981539042054e0c481538e62054e39d81538e86054e3a2815395a2054e268815382c2054e14d8153874a054e125815384a6054e0a981af828e06be57081af8dce06be04883c280f7203403dc81300f715b403dc57700f70b7c03dca8900f7090403dc50f00f7001c03dc27500f701a403dcae500f72b1c03dcaef00f70aac03dc57500f70acc03dc57300f70bcc03dc26f00f709cc03dc79900f70a7c03dc2cb00f70df403dc1b500f708e403dc0f300f706bc03dc88900f70ba403dc25b00f71b8c03d41b5958e06d657781b5853e06d616581b586fa06d611c81b581e606d60c481b5911206d6285834881e709d4079c54101e712cc079c3510611001e2b680078aee001e16f800780d2001e57280079596001e563800795de001e15580078562001e2ba80078566001e2b98007800e03ce28780f385e603ce12880f3849203ce04980f381e606d644381b5911e06d608681b5836a070e40681c3835e070e16581c386fa070e56c81c38472070e26881c38956070e12781c3842e070e57081c385ea070e12181c38776070e57181c38a0a070e45281c38722070e11781c395a2070e12d81c3811e070e03d81c38d5613f20daca89036b09040dac821036b2b2c0dacac7036b2bbc0dac29f036b0b2c0dac37d036b2b640dac7eb036b2b5c0dac543036b04dc0dac5fb036b0b6c098c5630263012428e410d8a1e0436404810d8e8a0436165810d86fa043611c84d081e7001c079c2b101e715b4079c06901e7143c079c25101e715dc079c2df01e72a24079c2ab01e715d4079c57301e703cc086c809021b1d14086c10d02632b64177410d84820436563810d95de043608681318b7e04c6109813185da0412086c223021b0bcc086c50f021b0904086cac7021b2bbc086411988360daa086c37d021b08e4086c3ad021b1344086c31f0a8503ce00380f3856203ce2b680f380d203ce56580f38a1e03ce12480f38aee03ce16f80f3951203ce12080f395ca03ce56380f395de03ce2b980f381e604360d7810d814204361e0810d848604361dd810d95c20436571810d870e0436329810d83860436107810d845e043623f810d95a6043611b810d9146043608681198e2604660f38ad88143143c050c249014306bc050c2510143028408cc55f023308dc08cc0ab02332b6408cc82102330df408cc7eb023317ec0da40f380d203ce56580f38a1e03ce16f80f395ca03ce07981198842046602f811984b6046656881198f320466103811984ae04662ad811995c60466121839081e7001c079c2b101e715b4079c06901e72b2c079c50f01e70924079c25101e72b94079c2f301e715dc079c2df01e72a24079c24101e72b1c079caef01e70aac079c57501e70acc079c07b01e703cc08ccae302330eec08cc09102330df408cc55f02330bd408ccad1023317ec08cc371066901ee569807b830e01ee03d816881e70904079caef01e704c4079ca5501e70464079c23901e716fc079c0f304e30f74138cad904cf263c0f041198a1e0df2079c23901e716fc079c3dd01e72b64079c3ad01e72144079c1e101e72084079c0f3023107de28781f785e207de27a81f7842e07de56c81f78fd607de41081f7895607de25b81f782420b9a003c50f000f001c1be419588420652098cad7026304dc098c2dd02630c7c098c319026312cc098c18902630de4098c131032b2b840cac05f0a01001e03480078ada001e572800785e6001e15980078556001e0ca80078fbe))))) (q (q (q (ReplayFast.packedGroup 6 0xb860b281ea842f349410bc2171a45073612a81cd9c92073216fc15505bf0e3416fc401092d07367318112828b061c0584113839a044e72f8113828a044e73c81138002044a164cb7f09650ace29f849c832f065c1ef42b1886a092a12ccd2504b30ccc691413b95c204ee729813b87c604ea08bcc79022f045c63b413b9cba04ea10ac46b0429068e0d18258855710cc12a429f968e1272146c2fb051b068c146c259051b363c146c3b7051b0744146c435051b092c146c0f9051b0954146c433039f0ff40e7c1cf051b371c146c3b1051b087413ec44f02ad00fe01f8ad083e7023c1244145828a110a0b0c16103e505660b0815882cb05840b2400b828a002a0e6c145039909c60a283fa82af11f40ab4017802e09c623e844684cf11f4133c017061d096623e8d7c84ab05147184023804634d2014c0291a05094e0118d36849f11f46bf424d88fa3602125c1451c6508be0a28e3483fb00a468041a184b22b6a0b9c0d7081103e60d080f99c9a03e672480f99cc603e673b80f9887a03e600080f983fa03e60b980f99d4a03e629b80f8845b06e411b4223831209f2108c28103ef037c15e41e785922bb20e9c42319e904ee721813b9cb2044e0d081139cea0842074cad901d30a2c074cad901d304ec18240178046005e07480178226005e56c8017802e074e0ff8d3a8227008c089c21d01d1008e01480238046044e680811383ce044e56b811383a6044e0898d0a83cf00a40f3c02303cf0f34680414587ca0516570814584aa05160a28ae281d334d4074417b849205ee126817b808e030a014c02902c332f40b0c189197505161d58145828a2b4209ec17903c102960d080a582f60296052813d82c204f671d813d85ca04f6723813d9cee04f672e813d887a04f6739813c832f065c10241db95a2076e3a18500838739340e1ce610387398c0e1ce530387145c72341bb85ee2bb2077c0ef063506d64568362835f22940b041a19d4206861218e9e832b2b1c5774153868a054e1a681538fbe054e0cc88a0829f0bfc2b2414b857e052e00382bc82930e3424f41318fce2282095c66b0989046e569811b8916046e133833a81f3390c07cc43b01f3397c73940078236001e00380f88237001c08dcadb0237064c572410d847204362df82e881ff140c07fc5c506f903e656d80f984e60d12079c09301e719c418e40d9829e03660a584aa81772b6405dc1490601028656980a1894a02860ed81e081372b5c04dc2e101372d1416d407b95ca01ee202854880d316ec034c4fb06f901865728061883a01ea003cae5000f001c030c41d00c30184034c06900f7061c0a1406980d201ee563807b95de01ee565807b95ca01ee030807b8ae601ee159807b8aea01ee155807b800e01ee04d807b817601ee1d4807b8b7e01ee56c807b8b7a01ee11c807b80f6028620e80a194fe028605080d995c203664b880d992d603664b180d9892603660f080d9890a03661ee80d989d204b2050c261014102ee2b980bb856602ee2ba80bb855602ee03480bb958e02ee57780bb959602ee57280bb800e02ee03080bb813602ee03d80bb883a02ee53f80bb815602ee4b880bb897e02ee57080bb831602ee1e080bb892e02ee05083a881572b94055c1870157046c09640a18bb602862dd80a18bf202862f980a181e6016a04dcae50137202404dc74301371d1404dcad10137143c04dc3a901370bbc04dc08f01370ffc04dc23901372b6404dc223013712c404dc18709e501ee572807b883a01ee537807b94fe01ee563807b95de01ee0c4807b911201ee447807b85fa01ee25f807b88de01ee093807b825a01ee1b3807b95c601ee08d807b826e01ee1c6807b832a01ee07c807b90120f82030c06900c32b1c030caef00c3001c030c41d00c329bc030ca7f00c315d4030c2b300c32b4c030c06100f7062403dc88900f71c4c03dc88f00f70bf403dc46f00f7049c03dc12d00f72b8c03dc19500f704dc03dc80900f703641f04061800e0186030807b80f6026e287837c80f72b4c03dc06900f72b9403dc41d00f72b1c03dcaef00f70ac403dc57300f708e403dc5bf00f717c403dc5f500f717cc03dc07b01372b6404dc4970137203404dc0f101370f0404dc3bb01372b8404dcae30137258c04dc1e1013713f404dc3dd013712c404dc093013719c404dcad70137094c04dc217051900c6018830480f72b9403dc41d00f716fc03dc5f300f72b6403dc49700f70f0403dc3bb00f72b8403dcae300f725ac03dc96303cd01860348061800e01861558061856201862ba8061856601862b980618aee0186287806180f6018604d806180c2028639d80a184a2028608680a186a20df2030c57700c315cc030c2b300c315d4030c2b100c30aac030c06900c32b1c030caef00c32b2c030cae500c3001c030c50f00c301ec030c09b00c32b4c030c0a100c30184055c0ab01772b8405dc96b0177258c05dc0bb01ff03fc095c24902570944095c093025707dc095c55f02570eec095cae3025713f4095cad9025716fc1be40ff883a03fe3ef80ff896603fe23480ff869a06ea05dc35106f902ae28780ab80d202ae57280ab958e02ae57780ab959602ae00380ab883a02ae53f80ab855602ae15880ab8aea02ae15980ab8ae602ae2bb80ab878202ae0d480ab85ea02ae05580bb8fbe) (ReplayFast.packedGroup 6 0x15d403cc5090719018e0dc806395b6018e00f8063883a018e576806386ce018e1b98063843e018e56c806395de018e4338063958e06da01fc3f1007f01ec08b401f803e00fe572803f95b600fe1398296807b2b6401ec7c5007b0e9401ec08f007b0ca401ec6db02d5007e00f803d95da00f628782cc803f2b9400fc187003f037c00fcaed003f15d400fc063003f00fc00fc29b003f2b8400fc9e1003f007c01ec7df007b0e6401ecad1007b2b1c01ecaef007b01ec01ec2f3007b023c01ec1c7007b055401ec16b007b00f40fb406395da018e2b680638982018e256806381622b8201fc1b9007f08fc01fcae5007f00fc031cadb00c7062c136403f95ca00fe0c3803e809b0ddc042403f81be00fe04a803f958e00fe577803f809a00fe13d803f869a00fe01f80638bfe0ea2026caed009b2b94026c095009b2b1c026caef009b2b2c026c069009b007c026c7df009b15d4026c573009b0af4026c03f009b1184026c38d009b1164026c08d009b0f54026c28b009b0a3c026cad7009b2b64026c861009b12cc026c713009b1424026c123009b1204026c20307d900fe576803f857a00fe572803f812a00fe563803f95de00fe565803f80d200fe2b6803f8aea00fe2b9803f898200fe0b8803f89ce00fe163803f848600fe1a1803f95c600fe1c8803f951200fe568803f848200fe03c803f8bb600fe031803f841e00fe0af803f809a00fe047803e80c72bbc031c5bd00c7080c031c54700c7048c031c06309710256576809595ca02560fa8095885202561a1809593b6091a042c86101d101e6159837c80c700ec2a0401f95ca007e0c3801e805f0b7c572401f95da007e00f802f8a1e0b3200fc01f005f0d14017c01f005f09cc56d401f95da007e2b9801f805e007e572801f890e007e00f80638396018e0dc8063838e018e0d9806395a2018e2368063882a018e28780638752018e1ca806384ea018e3cc806393c20b0a00fc02f003f2b9400fcaed003f05c400fc01f00c7018c03cc50f01b9018e57680638ada018e2608063805e018e214806384ca018e56580638752018e57780638bb6136a00fc273003f00bc00fcae5003f121c00fc41b003f09bc00fcd0b003f37fc00fc275003f2bb400fc56d003f3d5400fc575003f15cc00fc4c1003f2b9400fc02f003f01e400fc171003f3d9c00fcd3b003f3bd400fcd87003f005c00fcae1003f394c00fc9e1003f12b400fc265003f2a2400fcacb003f0ea400fc2f3003f0bbc00fcaef003f065c00fc239003f16ec00fc5db003f03bc00fc155003f371c00fc2f9003f053c00fc467003f11ac00fc063003f1e6c00fc799003f032400fc085003f0f3400fc83b003f0d4400fc82b003f067c00fcd9f003f025400fc4f7003f07f400fc3f9003f2b8c00fce7f003f023c00fc22b003f365c00fc271003f2b4400fcd23003f0fd400fc749003f115400fcd31003f10bc00fc2e5003f0a1c00fc31d003f364c00fc449003f0fcc00fc44b003f10b400fc2b1003f070c00fc0a5003f007c0b4c28f02bd02161ea8ad680c71934031cad100c7023c031c06302d5007e134801f84ee007e13a801f9dea007e3cd801f8f32007e064801f8ed2007e415801f812a007e571801f9cfe007e27b801f810a007e047801f8456007e578801f95a2007e3a4801f814a007e0af801f803e06aa04ac09509ed00be572802f805e05a656d816984e60a5a017caed005f2b94017c29f005f143c017c2cd005f15d4017c3c1005f2b84017c3bb005f2b8c017cac7005f2bbc017c2f3005f090c017c169005f037c017c187005f01ec017c155005f0e44017cad1005f071c017c08f005f05ac017c063005f07a4017429f95da0a7e14f830b8a1e0b3214fcaed053f10a40b4c34315c9023615e808d82d2023604683d8843f2b9410fc3a7043f0bf410fc54907a9065e0cb821e8527111410f42318aca08c65a0855c845308c4114c229018508be577822f871a08ba12ac38d081502f605e80e084232b94108c18704232784108c2ff04231454108cad70423105c108c21104ab072c3cc4253895a2b82014ccfd0051093e03f8154844f140c113c5c50bdd03de62280f7988e03de1dc810a81070204041c083044d026e56b809b81ee026a126c7df0449092e3f38224832f065c577422f95de08be178822f853e0a4a0e2c3110699008e01181c483fb094c0e24029805234620f5c0291a2d067e0fe8d1682cb05940cf415982b207aa0c1c18304a9063e0c7822e831b063412541c5838a09320e0c1c1049d0a1e185824e815702ac569403f807e0a1a198c33115b504160828aec81ff03fc576430186022b5a0a2c14515c90cce15284ec8637363c18dcd1306350cc638984b4864f0694193c38f00e10c7e0e5831f83721e7218ec437045d09fe170844e800310fc000c00104ff09fc73b408781f2021e0438e68863734b40d141cd9c9a073621981cd88720732176c9db08a902e657180b9894602e624480b981720d720f9c16505d9078e13a81e3838e07ca046c08d02d105060a08ad682c3078c0b0431589320c565b3847e861f34b4187c1a31b1d0c262e2851a86030b64180cb4305b50bfe52680ca85ef2bb417bc50f05ef0b34003409b850a026a13ec27d02f90bb60f5827d84fa0ec20f2c16103cb078c0f2c1e505db324c173c50700d9)) (q (ReplayFast.packedGroup 6 0x604578403395c200ce1ba8032811b1f94046c651011b249c046c66702dd022e56c808b95de022e11a808b8512022e181808b85e20522025c04b05b9021600d82f680f30ed407d406b883a01ae20f806b8836094a031c25b00c71b0c093406185920892028c8311b3d01361db804d87b601366d0804d82ae01361e6827e8087008c021cd9700870fd4021c42f008707ac021cd3100870a1c021cd9300870fcc021c42d0087063c021c01700870fe4021c00b00870ac4021ce4d008710e4021c1650087344c021cd2d0087068c021cd8f00870edc021c3fd00870aac021ce49008703e4021ce630087044c021c2e5008705f4021c3af03e500fe12d849a80770d9c01dc4870077015c01dc04315e100ce18a8ae0804b0f4c012c26f004b0144012c563004b1334012c4d70415007e1ab829280032b84000c1c30003000400fce53003f392400fc0f9003f397400fc0d5003f39e409d401b803e006e00d8025970600960a28ae08037006c012caed004b143c166401b95ca006e0c3801b95da006e2b6801b8aea006e260801b803e006e572801b80c2006e1d4801b8112006e012801b803600ce20e8033890e00ce25f8033878200ce570803381be00ce276803395ae00ce01e803395de00ce3ef80339b0e00ce69d803395da00ce5728033803e00ce0128033875200ce25f8033883a00ce2438033878200ce570803381be00ce01d80339a1600ce2ba803380c200ce044803389da00ce56b8033879a00ce0cf803383fa00ce6cb8033802e00ce6cf803387ea00ce0fd8033803600ce3f380338bb600ce0f1803398be00ce07b803383b200ce7298033819e00ce73f803395c600ce7b380338ada00ce7aa80339dea00ce17c80338b7e00ce30080338bfe00ce2308033898e00ce56c80339b8e00ce0cb803385ae00ce08b8033800600ce0f28033885e00ce6ff803384ba00ce67e8033801600ce18e8033899e00ce6898033889200ce6998033850e00ce6c9803387e600ce146803382b200ce0de8033806604b201dc5750077107401dc03b007f06e401fcaef007f142426340258036009613a8025852e2b9200dcae50037061c00dc0df00372b9400dc3850037006c012c01f004b1074012caed004b0d9c012c025007f022401fc03f009b0984026c4bf009b2b84026c12d009b105c026c799009b0204026c1cb009b0ad4026c5090a5900fe012803f803600fe00f803f883a00fe576803f86ce00fe130803f897e00fe19e803f95c200fe2ff803f95de00fe27c803b958e00ee260803b8aea00ee2b6803b85fe00ee2958ad6804b006c012cae5004b007c012c41d004b2bb4012c487004b090c012c367004b00ec012c0cf004b0984012c4bf004b2b8c012cae1004b08ec012c417004b1e64012c0c9004b072c012c2b5004b0b8c012c509004b0af4012c4c1004b15d4012c1a5004b02ac012c38d004b03cc012caef004b2b1c012c38f004b032c012c211004b04e4012cad9004b2b8c012c8a1004b1bec012c6e9004b0ba4012c025007f11c401fca91035d00ee00d803b95ca00ee00f803b883a00ee576803b86ce00ee243803b80ae00ee121803b877e00ee067803b84c200ee25f803b878e00ee19e803b84f600ee571803b95c200ee0c2803b82fe00ee11e803b825a00ee035803b80b200ee568803b914e00ee01d803f80c600fe1cf803f81c200fe05e803f800600fe0e5803f847e00fe171803f857a00fe260803f8aea00fe160803f871a00fe56b803f95de00f656382fe807706e401dc50f0715006e06f801b809a006e572801b803e006e20e801b95da006e243801b80f2006e56b801b8542006e577801b803600ee1d4803b847200ee2df803b878200ee570803b873200ee568803b95ca00ee00f803b883a00ee576803b890e00ee1e0803b95c200ee1b3803b8a1e00ee047803b807a00ee166803b82d600ee02f803b8aea00ee045812e80372bb400dcae50037007c00dc41d00372b6c00dc04d003701e400dcad700370a8400dcaef0037152400dc3670037116400dc2f90037342c00dc3cd0037067c00dcd9f003737fc00dc4870037090c00dcef50037361c00dc017003734ec00dc1fd0037365c00dc3f5003707ec00dc27100370ea400dc23900370d4400dc1a1003717fc00dc5f3003716fc00dc4b300372b2c00dca8300372b6400dcdc7003700ec00dcf6700373d5400dc42f0037317c00dc0cf0037143c00dc3c10037065c00dc31d00372b8c00dce7f00370b3400dcae10037394c00dc449003715cc00dc5750037258c00dc96b003700fc00dc38d0037045c00dc0f70037000c00dc06d0037079400dc15d003733f400dc4cf0037344c00dcd3300370a1c00dcd9300370fcc00dc28d00370b8400dc1590037324c00dc01b010b0784042c6fb010b1934042c329010b097c042c1470a5101e6026807980f2021656d8085803e021620e808595da02161b38085843e021615e808595de02161c784de80f32b9403cc1cb00f3071c03cc1150f31013606f804c80c7056c1be404d95b60136572804d803e013620e804d95da01361b3804d80c6013656b804d85420136577804d80f201361a8804d809a02161c680858aea021628785ee80f306e403ccadb00f32b9403cc01f00f3107403ccaed00f30d9c03cc4b300f30ea403cc03b00f3143c03cc2cd00f3) (q (ReplayFast.packedGroup 6 0x26c0e8c25515ad049620e8124839f16ac132406980d22bba050c0eb0141006600c8ada839b1f7c16a41c395b6070e43084ba812b14bc04a40d58db203520dec4fd15a506ee2538ada835f107c26a4105820a2bba0d5c33715d9011e023822883431254572412f825e2b920b2c24d15b5018e0c4806280c3018456d41638982058a014c3cd005104561208140809b0624026c41d009b1b1409340239b92008e56c8023843a008e011804d9b2e01361f8804d82c201360f5804d9a620136143804d9b2601361fb804d885e013618e804d98be0136133804d88620136138804d95ae01366d0804d821201360e9804d87e60136036804d885a0136026811585c20456158811587fa045608a81cc809b0594026c31b009905460a882e8833f2b940cfc0e1033f116c03d411795da045e28782cc81370a041b64031806a00c2034caed00d301a404dc50f06f901a6034809b95da026e28782cc80d32bb4034c06901370d4404dcae501372b2c04dc0bd0137026c08bc12f022f0eec03d409b800e026e00d809b95a6026e2ed809b8aea026e2b9809b8b76026e2de809b88c2026e2fc809b8bfe026e1c6809b82e6026e168809b8902026e242809b867a026e0dc809b857a026e284809b851e026e389809b82be026e259809b84ea083a034caed00d32b94034cad700d3045c034c0bd00d315cc034c57500d301a404dc3830137026c0cfc38d033f04bc0cfc3bb00f506461c6812e81932634064cad101930a44064c40d0191042e01a810a831725c40c5c4ef15c905c6572817188b205c20c3ca4b030f258c543418595da06165728185865a061619b807a83032bb40c0c007037505f60448366825704ac0bec09302fb19a4124416f9b0e001a0b6cc7902db0d8463b416b81ae11320b4c96b09c1056e266822c80672b84019c6cf00671b64019c25d006700cc06ac40d01a905660ec815982c2056667e81599a260566696815985f6056610e815985c205661738ad8829310b40a4c1d10293371c0a4c3b702930874187414783120d9a058c377016303ac058c1730163029c0584145863205160c982d682773d9c0cb411795da045e28782cc820b11640b64103834a0aea051c0e301470394051c4ff15a102860c480a181ae02a203dcaed00f7143c03d408d81462b4a03dc2cb00f72b6403dcac700f72bb403dc2cd00f7001c03dc01b00f72b4c03dc37d00f708e403dc57300f715d403dc4c100f72bbc03dc10500f72b2c03dc06900f72b8c03dc14500f7040c03dc08d00f7062403dc11700f70a6c03dc07b01432b84050c155014305cc050c13b014302840a3c2bd028f0db40a3c1cb028f06e40a3c39715a1028656980a195b202860d280a1806a028614280a185d2028611180a195ae028637180a18dce028605b80a082771b9409dc66b0277043409ccad1027306941b6408d958e0236577808d95da0236034808d820a0236165808d95b20236166808d800e02362ba808d8ae60236081808d828a023600d808d95a60236571808d89660236046813984e604e604981398ce2148a081caef02070ddc081c86102072b5c081c13702070294081c5910207164c081c15f020705cc081408d828a0236165808d95b20236563808d95da0236166808d800e023600d808d95a602361be808d847202362ba808d89820236577808d820a0236565808d95c60236259808d817e02360c9808d84e6023616b808d8532023608b808d8536023603d808d827602362ff808d95ae0236570808d82e60236121808d86ce02360468139816e04e620e81398272051e06f81478236051e1c881478ebe051e34f814795a2051e1bf814782460db20a2c2cb028b2b640a2cac7028b2bb40a2c2cd028b001c0a2c01b028b2b4c0a2c37d028b08e40a2c575028b13040a2caef028b04140a2cacb028b2b8c0a2c275028b223c0a2c887028b1f940a2c7db028b0c5c0a2c0dd028b04ec0a2c243028b0f040a2c139028b2b840a2c075028b2b5c0a2c0bf028b037c0a2c179028b258c0a2c155028b0e440a2c28501b70db456840bf95b202fe06d80bf817e046a09dc3d7025d04e656c813995c604e61218139878204e6570813980ea04e605b813983e204e605f80de816f295405bc963151101d6570807595a601d6571807592d601d64c78075914601d62488075894601d605b8075893201d636480758da601d2097c497025f2cbc0b8411795ca045e1e5811793c2045e1a1811795c2045e11881178836045e2fc80b4822b2b6408acdc9022b087413e411395ca044e1dd844081532b94054c2a50831028e08a80a395a6028e089811a8117149c045c4cb04610066433833080272bbc009cad9002716fc009c3410027022c009c0a90027028c118400d8a1e0036577800d8026003600c800d801a045e178811785ea045e1188117859e045e13b811784d2085208ac69f0235044e34980df81be2b4a079ca8501df136420340e986122b62070caed01c3143c0ce40df83c2098a06ac4e103c1033e1fe80cf839e033e6e480cf85ce0b82064c52506dd02f62b68aec814b2b5c052caef014b029416e4055824e015602a838a8163134c56c40ab86ee02ae1c680ab95de02ae43780ab871e02ae43380ab80fe02ae1f48304814b0a0c20140958a6202560e4809595e20256124809580420942047c191011f) (ReplayFast.packedGroup 6 0xa9c01dc1230077094401dc2490077088c01dc00f0077009c01dc04f0077008401d407d800e01f605e807d8aea01f6260807d95ca01f602a807d8a1e01f600e807d879601f60c9807d80ea01f61b6807d81ca01f603d807d914201f6542807d80fa0236209822280f702f403dcae500f7061403dc07b011b2b1c046caef011b17fc163407d838201f6572807d832601f60e3807d817a01f6260807d914201f6546807d824a01f6389807d949a01f6284807d95de01f61c681a08097130c025c0a700970d44025cad7009704dc025c04b05b101d60c981d280ab066402ac1d300ab064c572401d95ca007600e8055839e01562d18116803b04d400ec055003b01f400ec01d00eb064c03ac1d300eb066403ac13100eb0c8403ac50f00eb062c03aca8502cd01560e08055810a015603a8055826a015603e805581e6015600e805584e601560c9805583a601560a98055833201564508055826201561908055835a015612b80558a1e01561218055878e01561da805595c201565718055828a015614a8055862e0156020805595a201564538055819201562518055869e015608f819a80830d6c020c1c700830394020c04100a901d60428075838201d609a807580fa01d60798075803a01d6139807595ae01d60c9807581fe01d60f98075853201d656c8075833201d65778075914201d60f880758fb601d63f28075864201d60d6807584ae01d62878075848601d6570807595c601d60c38075862e01d60468075823601d603a80db81c6036e0de80db81be036e09680db8d2a036e16080da828b258c29c413584e604d60bf807a81e704d4079c0f3028b2b5c0a2cae5028b05140ca41f38326074a079c0f303e7107c57240f38a1e03ce20e80f384e603ce07981f389820b3209ac273026b04d40f9c0e103e705fc0e84135883a04d600e8135826a07ce09881f3833207ce1a881f383e607de4ed81f783a607de54381f787ce07de2418ae483e7107c5724135883a04d61398135864204d628781358ac604d65728135891a04d620f813584e604d6079813589b204d60e98135898204d654381358bde04d6526813482ff2b2c0bfc25715c901f64ed817e803b07cc00ecae5003b225400ec189003b07fc00ec4c1003b01ac00ec05f003b007403ec0cb00fb147c546405f8a1e14ca00ec1c1003b090400ec895003b2b9400ec1ff003b130400ec06b003b1c4c00ec007003b062400ec1f7003b142400ec575003b15cc00ec1f3003b09cc00ec05f003b055400ecae3003b095c00ec1a1003b020400ec07d003b0e7400ec01d03f304a40fcc35b03f30b4c0fcc2a703f32b440fccad703f30b6c0fcc1f90a7507de44a81f795ca07de0ff81f7898207de03581f7912207de0e581f7855a07de0dc81f780c607de3cc81f7882a05fe1a1832080bf070402fc05f02ff22540bfcae502ff07fc0bfc4c102ff01ac0bfc00702ff15d40bfc1f702ff06240bfc1f302ff222c0bfc71302ff14240bfc15502ff05e40bfc17f0407014c101cae10535014e0e0805381c6014e56880538cd6014e56c8053895a014e2878053852a014e453805392d6014e1228053827a014e148805386fa014e11c805282ff07040bfc1ff02ff15d40bfc89502ff2b940bfc4c102ff01ac0bfc71302ff001c0bfc18902ff14240bfc15502ff04b40bfc08106cd017e0e0805f912a017e572805f83fe017e260805f80d6017e003805f83ee017e56c805f8312017e0e9805f83e6017e445805f9122017e389805f84e6017e072805f86b6017e0e3805f86d6017e1b6805f82fe017e093805f801e017e570805f834a017e02f820380ba080e2478203895a080e287820392c6080e4b5820383c2080e1da8203896e080e3e2838a83ff143c166413d810a04f60e0813d81c604f60b9813d827a12920fbcae503ef06240fbc1f303ef22540fbc27303ef07140fbc0ff03ef2bbc0fbcad703ef29340fbc50f03ef03740fbca8d07d507d60be81f58a1e17ba0f9cae503e7073c0f9c5a303e7143c16641cf883e073a0f8cacb06a907b605e81a683d32a340f4c46903d303fc0f4cad703d329340f4c33915dd073e05e85b8839b021464841c1810a2b4a041c86f010506a656d81a98fbe06da0b5c0230a4103fe18681d2818710740e740878792021e0438154808b073456d402b850e00ae0e0802b9a7600ae0ff8d2c80372bb400dc50f003702f400dc007003715d400dc5730037130400dc0dd003700ac00dc1b30037030c00dc01b008b0e541be401b817a006e260801b958e006e546801b949a006e56b801b8482006e07a801b838e006e568801b8546006e0e5801b95da006e003801b8036011656980458aea01162b98045878201161dd804595c2011657180458c9a01161958045863e01162068045800a011609b804581fe011602282da81872bb4061c50f01872bbc0f3402b8a1e00ae128802b849200ae11b802b842600ae106802b843200ae061802b835200ae015816b877605ae1da816b95c205ae03d816b819605ae120816b82d607a60f481ed949a08ba0f4cad703d30a040f4c0fb03d30b740f4c2db03d30c8c0f641e595da079628782cc83c734540f1c3cd05c1019e03381e380e6078e06b84ec83a709cc1a640f581ea2a120adc4d702b504962608124806300c40aa41d180f62b9204dc16b0137)))) (q (q (ReplayFast.packedGroup 6 0x2f608781c0815f0cd40e04085810a031204fc1e10381027619781c08127263c0e0408d8522070203ec085094901d633581c080d31c540e040538e220702027c7130381012637381c0808b02141b7401580b2005600a81288077064c01dc2730077218401dc86f00772b6401dc1c515dd006e572801b80ce106200cc1c1003301a400cc055003300ec00cc04f0033014c00cc04500330b5400cc7e700332b9400cc18b00331c4c00cc4b500330ddc00cc1e50033006c00cc4af00330064024cad700932bbc024c0af00930374024c2f500930d94024401b8382006e0f2801b95ca006e029801b85aa006e3f3801b808a006e01d801b80362b62034c4c103c901562878aec80a7002c576404f95da013e01d804f8a1e013e077804f80a6013e576804f950a013a029c19d00a7143c576404995ae0126024842a809f143c0b3403b838200ee13a803b84e60b52019c575059900a65728029878e12f200eca85002f2b1c034400b803a002e1e5800b8a1e002e00580179126005e00b802982ce00a60ce8a84802f143c00bc19d002f143c00bc055002f00a400bc02b002f005c019c03b00671074019c00b0067224c019c89100670074019c3cb006703d4019c033009f2b8c027cae5009f064c2374033838200ce0428033852200ce18b80be805708e41be4017803a005e0058017802e00ae449802b84e600ae01d802b879600ae0f4802b817a00ae0f6802b844e0882014c085005300ec014c00b0053224c014c89100531f7c014c50f00530074014c273005300cc014cad9005300ac014c48b0053024c014c47900531324014402b810a00ae005802b912200ae00b802b84e600ae287802b8fbe00ae029802b8056013e0e3804f95a2013e1a7804f803a013e04f804f8066013e56c804f834e013e01d804f9126013e1e5804f81c6013e027807587de01d60908075823a01d656b807580ea01f6110822680eb2b6403aca8d00eb0c4c03ac24100eb29341a040538066014e56c80538076014e00580539126014e00e80538796014e1398053817a07a2019c08500670704019c03b0067002c019c89300671f94019c7db00671f9c019c89100671f7c019c50f00670074019c3cb006709cc019c05300670274019c0bd006703d4019c03300eb024c03ac48b00eb124403ac0f103c100ce0e08033810a00ce1e5803382f600ce23d8033848600ce5a7803395a200ce019834e80a70214029c1c100a7005c029c00b00a71f9c029c89100a71f7c029c50f00a70074029c27300a700ac029c09f00a7071c029cad100a70d3c029c6d900a7013c029c48b00a7024c029c31700a705ec029cae300a70eec572404f8382013e00b804f84e6013e287804f8016013e3ef804f9122013e015804f838e013e568804f8076013e449804f803a013e1e5804f881a013e07a804f89ba013e570896280570214015403b8a1e059a015c2b500570924015c0e309e100a61e581e8802f001c00bc50f0599002e004800b8a1e0b32004cae500130154004c50f00130074004c3cb0013001c004c07d00132b44004c193001301d4004c009001701ec005c73d00172284005c125001714cc005c00b002f11b400bc64d002f2d3c570400b8382002e1e5800b8e26002e092800b8aea002e3cc800b8402002e103800b8a12002e094800b82aa002e040814680130704004cd3b001301f4004cad1001302f4004c57500130074004c09d00131304004cae500130154004c50f00130f2c004c2730013064c004c075001301ec004c8a100132a34004ca8500130494004c71300130904004c533001300ec004c00b00132bbc004ca4d00132b5c004c1370013126c004c03f00130b6c004c20700131e64004c79b00131d24004400b8a1e002e572800b8326002e03a800b80f6002e00e800b8796002e092800b8016005e0d580178bfe0682005c1cd00170704005cae50017064c005c007001709cc005c05500170ce4005cdc700170a64005cd9f001705bc005c50f001701d4005c07b00172284005c7130017317c005c575001702f4005c01d00170f2c005c125001714cc005c0f700170764005c16100172b5c005c029001707f4005cd9700170fd4005c42f00170f34005ccfd00172b64005c507001701b4005c1e3001734cc005c02b0017364c005c3f300170524005c18f0017005c005c3f90017002c027c2e1009f1304027ca8d009f2934027c0ed009f0be4027cf67009f1c54027c711009f03d4027c07d009f2b44027cf55009f0274027cef5009f2b8c027ce7f009f013c029c19700a7014c046cd0b011b0d64046c159011b1d7c046c765011b068c046c13f011b363c046c3b7011b0ff4046c18d011b3934046c439011b03e4046c183011b0ec4046c157011b113c046c259011b085c046c749011b0d1c046c4250f31014e100805383be014e15e805380a62b82027c1c1009f001c027c273009f0154027cae5009f064c027c299009f2b5c027c339009f02f4027c01d009f0f2c027c50f009f01d4027c07b009f0494027c8a1009f14cc027c715009f1304027ca8d009f03d4027c07d009f2b44027c1bf009f013c046c201011b0af4046c053011b0a6c570404f8382013e56c804f86b2013e176804f8ebe013e3b2804f9056013e06c804f93fa013e0a8804f8a6a28ea01dcae50077064c01dc2a30077) (ReplayFast.packedGroup 6 0x1da01ec04f007b062401ecad7007b019c01ec46f007b2b8c01ec01d007b04dc01ec4ed007b055401ec35b007b006c01ecae1007b031401ec0a3007b072c01ec14700630ddc018cae5006301fc018c2a7012d006e572801b8a1e006e0c4801b8782006a011c00b00472b94011c18900470f2c011c9db00472784011c34300472b84011c50f0047106c011c077004711bc011c27500470744011c0290047006c0db400581c200165728005809e00160c48005800a008e1f58023800e008e0cf802380d6008e5468023802e008e157802380c6008e0968023863e008e415802395ae008e0fa8136802f0fac00bc0e1002f001c00bc19f002f2b9400bc06b002f2a1400bc1a5002f013c00bc189002f0afc00bc035002f039400bc025002f2b8c00bc0c5002f2b8400bc3c10979001600b8005834a0016070800595ca00160c48005800a008e0e580238062008e011803d911e00f60e8803d8f3200f61dd846c8063072c018c18900630ae4018c38900630094018cae30063028c018cae10535008e0708023809e008e0c480238982008e1568023824a008e546802380c6008e18f80239056008e56b802380be13b2002c017000b342c002c1a5000b0384002c189000b040c002c2bd000b1304002c573000b035c002c021000b0094002c429000b0494002c0f5000b2a34002cae3000b39fc002c00500472b8414d400580ea0016572800581ae00161e4800581c600160d2800586da00166c38005801600166ff8005809e001662f80059dea00160c48005852a0016453800592d600160518005848a001606c80058e92001639e8005818e00161f8800582ea001669d800582ba0016046800581920016002802380fa008e09e802381ee008e1e2802380aa008e0368023804600c60288042802f069400bc0e1002f2b9400bc017006306e4018c03d0063040c018c2bd00631304018c0d700632a34018c241006300c402bc1df00af009402bc26f00af2b8402bcae300af005402bc73d014500c62b98031802e00c6005803195ca00c63f380318a1a00c6014803186ee00c656b8031836200c616e8031826e00c61c18031820e00c6053803181d200c60188510807b06e401ec0e1007b005c01ec1a5007b002c01ecae5007b013c01ec189007b0fac01ec007007b2a1401ec06b007b2a3401ec2bf007b00d401ec23d007b090401ec03d00af1f9c02bc50d00af00a402bc37700af0adc02bcad700af0aa402bc13700af077402bc1d500af029c02bc26b053900f6572803d83be00f601280f8803f3cdc00fc197003f07bc00fc60b003d006e572801b803600f6208848680370ddc00dc01900372b9400dc01b007b2bbc01ec38f007b00f402bc06b00af13041cd403d95ae00f6033803d816a00f6299824e80372b5c00dcae5003705c400dc01b007b02a401ec115035d00ee097803b8be60502018c0eb0063035c018c17300630224055402995ca00a60148031801606da014c031005300ec014c86f00532184014c351005100ee005803b898200ee0db803b8a1e03ba018c8a1006300ec112402995ca00a60c48029805200c65728031831200c6035848680532bbc014c37700530064014c0e100530f04014cae10053032c014c24100530f9c014c23300530414014c48100531184014c53f005305cc014c12d005317bc014c5750061009e2af80278312009e00c802795de009e050802788d6009e0e48027825a009e1248027801e009e0138094804b144c012cae5004b0eec012c189004b11bc012c12f004b0a94012c08906f900860c4802181c20086563802195de008608981d0803b2b9400ec065003b01cc00ec17d003b02ac0a14015802e00562878015802a0076092839a802b143c00ac1b9002b2b9400ac0e1002b077c00acae1002b002c00ac015003b00741f5401583120056237801595c600560278015805200561e98015849200560108015804a005600b801580f2005601e801580b2005600a80578146015e02b809f8412027e3c8809f95ae027e0ad809f83862b6201ec04f007b062401ec03d07d501e60278079831201e6026807980b201e601e83ea806b107401ac189006b035c01ac509006b088c01ac007006b00d415f403d87a600f6124803d804200f6012803d883a00f6014803d81c200f6572803d80f200f656b803d807a027e577809f842a0d9a03cc41d00f3121c03cc02900f32b9403cc3b500f303ec03cc12d00f303cc1b3405795ca015e094805780f212f202acad900ab086c02ac5c5017500465728011831200460708011898200460618011890e00461e38011828e004602b80118032004656c801181ea004604f8011951a0046526801195ae00461208011910a00463ef801180aa004613a80118aea004603380118056004629980118742004624d801189da004609b801182aa004616d801185ba0046156801188c60046008838a810713b4041c0bf027900c61bb8031826e00c656b803186a200c6041803081f32b8c07cc0c515c1023e1da808e81e7115c079c17301e7117c079c46315e103c611c8aec81df0c1c57640ed839a05aa06fc12b0381008e0e680228147028c0e040b181620702067c1c1019f073406740db8382036e0e6815881b305b40e040d581aa0702021c1cd008503260e68160818b076c0e040bb8176070205fc3170381)) (q (ReplayFast.packedGroup 6 0x41c002c0ad000b143c002c237000b15cc002c37b000b0fac002c0af000b02142a5400395da000e56580038a1e000e00580038776000e0f38003825e000e56c8003800a000e13a8003800600260c28009833e00260c08009806600260a7800981e200262f980098bfe00262b98009809600262598009895600260008138800b2bb4002cacb000b0eec002c12f000b143c1eb400381c2000e0018005800a00260cf800983a20026565800995da00262ba80098ae60026003800995ca00261798009877600260d58009811600262dd8009805e00260af800983660026147800981ae0af2002c003000b0064002c00500130624004cae500130464004cad1001300045764005844a00160058aec80072b94001c00500070024001c86100072b5c001c37700070064001c2c50007074c001c22500072bb4001c50f00070004001cad100070394001c003001b0bf4006c03309d9002625d800980162bb2002cae1000b2784002c0e1000b067c002c1d1000b2b2c002cac7000b2bb4002c575000b15cc002c009000b2b94002c50f000b0bcc002c3bb000b06ac002c013000b12cc002c189000b01a4002c001000b0084002c0a1000b01ec002c46f000b0014006cad1001b003400ac41d002b071c00ac091002b00e400ac037002b04cc00ac25b002b0dfc00ac1b5002b02cc00ac10d002b034400ac765002b128400ac0d30139004e5768013833e004e070801383a2004e57280138356004e1dd80138aea004e1bb801390c20016572800580760642000c001000b15d4002c50f059900060058001809e00060c480018002001656580058fce0016286800580520016001800595ae001600d800588de001600e800580ce0016276800595c20016571800582aa0016072800581460016062800583960016018814280030004002c0e1000b3d54002c0050027004c00ac885002b000c00ac0290079004e07080139eaa004e0008013802600567b3819680272b94009c1890027004c00ac46f002b2b8c00ac00b002b038400acf55002b000400ac005002b12ec00ac275002b06a400ac50f002b008c00ac04f002b3d9c00ac05f002b009400ac3c9002b055400ac179002b009c00ac0e3002b039400ac043002b2b5c00ac03f002b014400ac241002b014c00ac01f002b036400ac02b002b005400bc0af002f0abc00b402b95ae00ae0c4802b801600ae25d802b8a1e00ae024802b86fa00ae01580558286015616680558742015603f805580220156156805585d6030200acd87002b2b5c00ac137002b013c00ac189002b2b9400ac03f002b3d9c00ac46f002b2b8c00ac075002b09d400ac01500ab342c02acd3b00ab143c02acf3700ab002c02acdff00ab3bd402ac07d00ab020c02acad900ab0a0402ac45d00ab0c0402ac1e500ab015402bc32500af15cc02bc29300af044402bc20500af1e7402bc74901d9007e03a801f95ca007e049801f9162007e0b4801f848a007e1de801f95c2007e066801f8e92007e1e0801f80b6007e00f80b480a713040f24051951a014626081e480872934021ca8d008713040f2402782aa009e09680278102050a012c04f004b0624012c067004b2b5c012ca4d004b2a341f5401381c2004e01180139eaa004e0008013800a004e2878013824a0e6a002cac70275000607080018046000657280018312000600280018002004e56580139112004e5638013833e004e0e8801395de004e26080138ae6004e28c80138776004e0d58013804a004e237801380f6004e14d80138026009e08680278076009e20e802795c2009e0248027816e0352000c00b0003013c000c18900030004013c7e7004f1434013c029004f2b5c013c003004f019c013c025004f0074013c01b004f2b8c013c155004f13b4013cae1004f028c013c1cb004f1d0c013c031028d000e572800380d60faa000c0e10003008c000c50f00030004001c1250735000657280018a1e00060708001804600060028001809e0006034800180a600060c4800188de0006571800180ea000600080038052000e13a80038fbe000e44280038fb6000e0288003828e000e02180038006009e039802788e6009e06b802780e2009e1f080278952009e0318027824e009e013805794aa015e3bc80578486015e1e08057811a015e1c8805795c2015e01a805784ba015e4538057838e02e2028c02900a32214028c18900a32b94028c50f00a30384028c02300a3013c028c06700a3051c021c38d00872bbc021ca4d00872a34021ca870087058c021c0e704f100060c480018002010e570829a80030384000c0230003002c000c03d000306a4000c4bb000309d4000c0150003342c000cd3b0003013c000c18900032b5c000c06700033684000c46f0003143c000cdff0003051c000c0010087017c2764001809e000662f8001817a0006064800183d600060fe800184ce00063ed800184ea000657280018792000608480019cfe000657180019dea0006034800180a600060c4800181ca00060518001818a00063bc80019b0e000667a80019b2e000667e800181b600061fa80019a2600060d1800183f6000669980019b1e00061388001850e00061db80019b260006067800187e60006155800183ae00060a48001863a000615880019c9a000621c8001810e0006000804380de010e0a680438702) (q (ReplayFast.packedGroup 4 0x15d4003c573000f1304003c00715c9001600080058016001625a800586ee001613a800581c2001600680058aea00162b9800589820016002800995ca001e287800781ba001e54680078482001e1a08007820a001e257800795ae001e09b80a4800b002c002c1bb000b219c0024001801a00062ba8001800e0006260800180160006070800183120006027800180020026011800995ca00265688009838e00260728009823200261b6800995c2002600a8009884e00260928009951a00260098009806a00261118009809a00264b580098482002613a80098fbe0026004801185fa00460a3801195de004604d8010802b2b9400ac0e1002b2b1c00ac1d1002b000c57740138aea004e260801381c2004e0928013951a004e0148013836e004e120801395ae004e1bb8013871e004e08284ec801f2b2c125400595ae001656c800585020012006c50f0599002602e8009801e00260e3800981ca00260a5800995ca0026287800984920026016800982ee0026199800982160026247800982aa00261938009876a0026040800981fa002657780098082002604a84b8800b0384002c14b000b038c002c0e5000b2b44002c001000b037c002c045000b03ac002cad9000b002c002cad7000b12d4002c165000b0ddc002c0b1000b05e4002c06f000b) (ReplayFast.packedGroup 3 0xae50003000c000c001052d000e139800395b6000657680018016000607080018002000e0028003844a000e030800383a2000e577800380062b92002c0e1000b0014003cac7000f0744003caef000f000c572400584ea00160058005800200160078005801a00162ba80058ae600162608005896a00161bb8005800a001e0d980078546001e003800983760026433800995ae002656c800981d200260af8009815a002609b80098202002604c800984320026106800995ca00260358009808e0026047801c800f0004003c00b000f12d4003c377000f0384003c00d000f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000100000000110002000000000100020000100000001120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000100000000110002000000000100020000100000001120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000100000000110002000000000100020000100000001120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 60, 92, 113, 128, 169, 184, 188, 224, 249, 252] 0x1200000100000000110002000000000100020000100000001120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)

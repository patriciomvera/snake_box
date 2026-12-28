import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x60040)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc3d802fe)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3c841) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f19b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6785f)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762ac5188b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19222443885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a2d2)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29451885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250)) (leaf 0x1e2384688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a22c44888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11a804)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xe0dba372)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124818)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x113189) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229c51887) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xeddd4254)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7c078)) (.fork (leaf 0x1d22a452829) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x11218d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc7d8830e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12621441803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212423809) (leaf 0x119882)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xdedb636a)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1181df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xa213424845)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x114197) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15226448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbb56f2dc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252)) (leaf 0x1e238468891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xced96242)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x12e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb65652c8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe45c124e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19231444885)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161f7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12581a)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf0dda256)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6604c)) (.fork (leaf 0x15229c44829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2344280d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc5d84306)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x10e21441803) (leaf 0x108609264))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23a4688c9)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1ba2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12681c)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x15229c14827)) (.fork (leaf 0x1121ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19224444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11c808)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2a452885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe8dca252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x10817b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x9211404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb45612c0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf21d434865)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x12223c46889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc958b240)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14a22442883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216428849) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fe2043f87b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd55a3344)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a29442825) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0xec5d1254)) (leaf 0x1131d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c49817) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd0599244)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x14e23c43883) (leaf 0x134838))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb7567236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xdb5af35c)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xc4581300)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12621c42883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdcdb2362)) (leaf 0x3883906a0cc19031461044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fa2043e86d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c43817) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c2d6)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a29451885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x129822)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 2 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10a20c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a23442805) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb3d60234)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12789e)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639471863)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd7da8248)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xeedd63aa)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x19231c24847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a44c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12a824)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd212414809)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a454869)) (.fork (leaf 0x18e23c44887) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11b806)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1288a0)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x17626c4988b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdadae24a)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1e23bc758af)) (.fork (leaf 0x1962ac4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x42004)) (.fork (leaf 0x15e29c51827) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xf15db256)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x73)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x114a27)) (.fork (leaf 0x15a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc6d8630a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c718c7)) (.fork (leaf 0x11621441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1e23b4688cd)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xde5b524c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1141df)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1141f5)) (.fork (leaf 0x16e25c49887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123896)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbad6e238)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2a452825) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252)) (leaf 0x1e234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3a05406805)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a62cc4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb55632c4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe35bf24e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x131832))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x10d1f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd95ab248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc057923a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a22444788d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19216424809) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fe2043f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd65a5246)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e189) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbd5732e4)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10c177) (leaf 0xecdd23a2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649490))) (.fork (.fork (leaf 0x10115f) (leaf 0xd159b244)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161e9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe65c5250)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021fc3e879) (leaf 0x106605408))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x105169) (leaf 0xdbdb035e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a24446885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xf25dd256)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x43)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc458123c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdcdb224a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd259d244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444887) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b2d4)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a29451825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe7dc8250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 2 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2a04c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x340580a012223044010) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11a884)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12781e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd75a7248)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117189) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x15229c51827) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xee5d5254)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e07c)) (.fork (leaf 0x1622a444829) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x11518d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc8589310)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424845) (leaf 0xb0559232)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xda19426845)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x115197) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1340)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213424811) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xeb5cf252)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a464869)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb6d662ca)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128820)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x15a29446885)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12589a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19626c4788b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xf0dda3b2)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x78070)) (.fork (leaf 0x1622a452829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6585308)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14622c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1c2374688cd)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12689c)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x123816)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c888)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe95cb252)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11221404805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a626c49883) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d622c2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1021f43c875)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1762744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd8daa248)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b45686d)) (.fork (leaf 0x19623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbfd7823a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xefdd8256)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1622444788d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a23442883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe2043f85f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2b45588d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd5da4346)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbcd722e2)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x106a0b) (leaf 0xecdd2254)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131e9)) (.fork (leaf 0x14e25c47887) (leaf 0x10f617268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb7d68236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xe5dc4386)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea394718c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xdbdb024a)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x54028)) (.fork (leaf 0x16e29c43827) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x64048)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x19a2b446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0x105159) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621c42883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f8bb)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ba2744d81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd2d9e244)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13224444885) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d2d8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1298a2)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5209404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a625c49883) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10c611420))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb4561234)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe1dbc24e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd7da834e)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13623c4688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbed7623a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12b826)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13e23c4580f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x120890)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11a22442883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf21a42c849)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd4da2342)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc571238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1ca2b452885) (leaf 0x14685c))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x122894)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b886)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe55c3250)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107145) (leaf 0x1d232454889)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17626c4981b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdb5af24a)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a23445885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc1d7c23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4c018)) (.fork (leaf 0x16e29c51827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf15db3b4)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3)) (.fork (leaf 0x15229444829) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1161ef)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc758730c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb214424847) (leaf 0x119802)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdedb624c)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1021fc2083f)) (.fork (leaf 0x1622b45588d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1161f5)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13222442809) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbb56f238)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x16a2a452885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x9a11406805)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xce595242)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23c474869)) (.fork (leaf 0x11e22443883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb5d642c6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe3dc024e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x15229444885)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x112a23)) (.fork (leaf 0x1762744d81b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x148860))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0xf05d93b0)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c648a9)) (.fork (leaf 0x11a22442805) (leaf 0x133836))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd65a5348)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x110189) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbdd742e6)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xed5d3254)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c244)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13222443885) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb85692d0)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc6250)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdc5b124a)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xf25dd3b8)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e0078298852f0a4c14bc297058d003e14b800f801e2d6a149cb3705270a4c59e429785260a5e14b8b40858f2d64163cb6116d50a4e14982c785222cb2149c293058f082c58e429384ee0a4e1498b0c84ef0af413bc27715f50af657982bd95ea142200ac2ad002b00545e942ad978a0ab61098bc6802b0054156cbb5178500561538015802a2ec2153cba3054f08345d24015802a0a9e14b82a7801e0a9e5cf82a797420a9e5c482a797160a9e59b82a7967e0a9e5ad82a785320a9e5c1829b96e20a6e5228b7285332d845b6400f852e003e0078b44852f0a5c14cc291165d0a5e14b829984162c7a14bc293052f0a5c587401584ee0052149c27705270a4c57e427784ee0a661048ae884ef09dc14cc275053309cc14ccad305332b5414ccac905332b2c14ccabb05332a9c14ccaa11455005600a829985260a6614b8299801e0a66148829984160a665c3829996c20a665b6829995fa0a665878299963e0a665978299968a0a665ad8299966e2cfa007c00f05330a44598400f801e0a661058b20801f0a5c007c00f16210a5e1498297852e2c02149c29305330824575429384ee0a4e1498ad884ef09d413bc277157909d655a8275840e2ada00ac01504eb2d845b74015802a09d614b8275801e09d61488275841609d6104827596ba09d65af8275969a09d613a829995d60a66580829996220a66590829996620a6659b8b4284eb0a4c13ac27704eb2b5c13acad904eb2b2c13acabd04eb025455b401584ea00561488015841600560078015852e005610480158526005613b801584e600565a380159692005659a80159662005659080159622005657f801596020056579801595d6005656b801595b200565648015957e005600a829995422a9a14bc209052f0a64576420995c208261048ae284eb0a4413ac27516650a46592829180062c9a13ac20b04eb09d4591420b962a082e1058b1684eb003c13ac2751625003e153800f8532003e581800f960a003e579800f95da003e570800f801e2b8a13ac27505230a9c5834275852209d613a8af085230a5c148c29115bd0a5e14d8297852e2b1a14dc2ad05370a6c55942ad9d060ab67408a9e854f09d4153c29915dd09d6148827584ea2b72148c29705230a44562429785360a5e14b8ab085373a0414dce7f15390a6613a829985262b6a13ac29104eb09d45614291852e0a461488aae852f39fc14bce7d15350a4e13a829384ee2b0213ac29104eb09d455642919cfa0a4673d8a9884ef09d413bc273155509d673d82759cf22a5a139ce7904e739dc54a426f84de38ea138ce3904df283471b400b80163482136c00b1a3d09ae0058d1c84d3002c68d426780163462131cd170017280c68a40098012002e533800a847f002411fca650015001e004800794c6002a002c005000f2984003423d800a08f652f80068477001411dca5d000d084e0048213948e002a001c0050007290c00340018002000e520800284230004108ca3f00050836000820d947a000a105c001041728ec00142098002082651b8002840f0004103ca33000508165078205940a2882101ca0d0407280c50f41ed940a07b65078a1c83d3280c0f4ca0d1435079e466800a83cb232400541e1918e002a0efc8c50015076e461800a839f224c00541cd9122002a0dfc88f001506ee446800a836b222c00541b39112002a0d8c887001506a6442800a8333220c005419790fa002a0cac87b00150646438800a831f002c0c7c86d0011061e005818790d600220c2c00b030b21a400441838016060e43380088303002c0c0c865001105fe005817f90c600220bec803000d05ee400800682ef1ffc00341758ffa001a0b9c7f9000d05be3fb800682db1fcc003416b8fe2001a0b4c7eb000d059e3f4800682af1f9c003414b800e052e3f280048293001c0a4c7e3000904fe003813f8fc2001209ec7b9000504ee3d9800282731ec400141158d16000a089c685000504463418002821f19fc001410d8b6e002a084c5b50015041e2d9800a81ff16bc00540fd8b5a002a07cc5ab001503d62d4800a81e3169c00540ef8b4a002a076c5a1000503ae2cf800281d3167400140e78b36000a072c5990005038e297800681c314b400340df8a56001a06ec529000d036e293800681b3149400340d78a42000a068c51d0005033e28d8002819b146400140cb89ea000a064c4f30005031e2778002818b13b400140b989d2000a05bc4e5000502d625b8002814f12cc00140958962000a045c391001102261c7800880ff0e34004407d8716002203cc385001101d61c1800880e30e04004406f86ce0022036c365001101ae1b0800880d30024034c3490015019e0048067868a002a032c00900cb0d04005406386360012030c3190009017e18b800480bb0c54002405b8626001202cc31100090156184800480a70bfc002405185fa0012027c2fb0009012e17c800480930bd4002404785e60012022c2f10009010e177800480830ba4002403f85ce001201cc00500730b840034037800a00de16e800680630014018c2d9000d00be0bd8000805b03a4004402b81ca0022014c0e30011009e0708008804b037c004402381ba0022010c06b0009007e0348004803b018c002401b80c2001200cc05d0009005e02480008023011c000400f80820002006c02b0001) (ReplayFast.packedGroup 6 0x282a28fc19b03a9143e28785028a3b01240fa451b93fe146e0d2851b811a086a28cc9f90a33121428cc0bf0a3301ec27845178a6e145e2a381ec8a2b107c0f4451392aa27ca288c9f11429143e504850f94ea1eaa286ca150a1b27ac286ca8513e1142e4938a0a8a071ea4504450193d62852272c55713ed138e27284e289fb1f2c42a44f98e5e13e639b84f993fe13e60cd89fc89eb1a7c27ac69b04b113ce37d89fc89e30234278c09703d113be50884ef8706260a276c8e909db1f1c49344eb824a13ae08c820289d319cc274c66f09d307941be44e78336074a272c23709cb1cc44ff42398aaa08e601e823989b2281a119c233047308e4272ca0109c71ce44fe40bb80ae02ea270ca1109c3254c4c3409f91ce26e204ec09d013f027c0f444df81f6075226ec11f09bb048c50b44db8592136e52982c489af1cbc3b244d1895a134653884a887970f2c268c96713f9132649684c995022492261ca0b098711d4261c9250987249c261c8970987235410244c18f8e13063e984bb8582282225cc92b09732a24493435f90360d7a098c1310405113622689fc88432644210c421142912de1618a08896b261450843cb87060f2e1e58a108187030c4fc44b38abe27da258c9fd096307d4258c6b5096306bc4ff44af92fa2842252c475094b114c1ad41f583ea27f2201c4031421128e35484a38d5e127e10b89fe86630cc424fc32b093f215424fc7c71411126e265861889331a6c3b444958052080a245ca15091708ac245c3c1069d121e5088487915625f2242c0bb13f111f6115847d843e11f6116847d942a11f64ff847d931e27ba23cca0b11cd0a7e14f8a0688ef120c12a447591f211d6478820483e707cc4fe438f8bbe0e3a234c8ef0cdd119e50084658d361d82231c22304ad114e47f845391ee0812228c8ad08a322bc0a7444f8c6e1c8a226c6a913fd053e0a789fa889723a4225c69b0cdd0d364fe834d869a1bea0f8c1f113f90fc645683f187e227ea16cc2d9142110d621a8dbe886710cc7054449886a370221ec4351b8510e62198e0c886b36ec21ac23d1b7910ce7038433847e3822217c9fd085f08ac0f843a98c6e0ea2216c22b085b27f4216c22b085b088c216c233085b27fc216c6a90df10f8e1f18dd088530f8c6e9442787c63752212c935084b24dc0e54355800e0d5220dc72113fd07e60fc89fc83b719bc0edc67903b7076c1d44413875a072a0a8c15113f5027e2b7809f813e27fa1fdc97d07f725fc1fdc93107f706d410242a5854a281a151c2a3140d0fc645683f1915e05421f7c34507df25f41f7c1a907df2284102412f8bde04be09789fc87db20241f6c81303d90f8e6e683e3800a373a1f0c15b13fd0f76115825c86f30de41eec8b513f50f6e4c18a1087b3205c1ecc8ef13710f5e41e81ec87a724cc1e9c81f0fd9044e50a811393de044e4f6811382260f4e09e8a18878b05bc1e2c547078b05b41e2c9fd078b08ac1dac9ed14290ea63178204874f088c1d3c21f074f0ea41d343ab80d6080a1d4ca15075324d41d4c9fd075325541d4ca0b075322844c443a7844a0e9e10f83a784460e9e4fe83a7942a0e9e1d383a987520eae10283ab926a0eae4aa83ab93120eae44b8a0a875328541d4c935075327f41d4c95507531aac1d4c6fb075303bc36943a7942a0e9e4fe83a792aa0e9e4c583a793de0e9e4788a0a874305b40f64391906207b21a6c34d071f17b4102438d931a27b21c5c21f13f90e2610f8389846e0b9a1c3c631070f18ec102438590620e16405885a8707257c1c1c957070727f41c1c3d314290e06505838191660e063e5892286ff135430c437d8baa0df62df820486f724d44df4367875a0d9e1d989be86cb172c1b2c5bb04090d8e2098363933a28521b0c15906c3056c101435f93f20d7e40e835f902e0d7e05f835f80ae28221aec9f706bb14dc2ad435b88ee28521acc23f04050d5e505835791f20d5e44b892a86a718cc1a9c5bf0ced00f64fb803d807a15521a8c9f706a3255c1a8c95506a327f41a8c1f506a3021c2ad434f88ea28521a6c9fd069b177c1a6c6ab0df50d2e4fe834b824a07da1a4c76114010d1e3b08a00868b260c50842a98552281a1a1ce751d090a6614c8d9a86830a646cc433f8532365a19ec2991b2908461088c5a8677084462c43398422315a19bc21118a90cb61088c52865308446284015802a2f92156c2ad17a10c961568bce863f0ab45e6431b855a2f2a18cc2ad17910a9e1538bae862f0a9c5d64315854e2eaa189c2a717510c461538ba6801f003c5ce430f801e2e6a14bc29717010c3614b8b7e85270a4c5ab430b85262d52184cb3716750c1e59b8b3885230a44595430585222ca2105c20b16350bfe1058b1884ef09dc58542bd857a2be217ec2bd15ed08261048ae685f70824572427584ea2aea17cc275157109ce1398aa885ef09cc55342f59cee2a4a179ca0f133d0bc6507894a85df28143c242eb941e1b12174ca0f0d850b9e3b38a0085cb0f044fe42e383ee27f2170c21f03ed05560aa89fa85bf1efc16fc90112590b762aa84cc85b7284416cc95512fd0b5e12b8a0085ab178c16ac5f304090b4e40d89b8859f282c167c7c7059f23a449142cd926a0b3649b81d0858f263c4dd42999b220a660008d9284233134108c211189d003e14b800f970a)) (q (ReplayFast.packedGroup 6 0x8e44fb43ef87de28422f3c5e713f50896111822489af135c50043d384760f4a276c4ed141511de23b8a0085bf0b7c50546e1930628421e5c991079513262648a0a89b7136c504431d800a0c7210dc21b13fd085610a89fe88e311c450a46df8eca280236dc92d1415168e3b18a00841b08342d146d98e3627fa36bc71d13fd1b3638f89fe85430a84503440188022842365c9e91429054e0a989fa829b05344fd46c58dea27f2361c97f14211b064c38a108d7b1c8c4ff46bb8de627f235cc6fd13f91abe37d89fc8b731bdc4fe4531842616e225ec0030a61081e10384bc88e711cc50a446f88de2852353c79d140d1a96003888084b7096c500425984b22802310c62113f510162028a108813102450846a392fa284212ac2551401095e12b8a008c47188c4fd46198c3227ea30ec61d13f5162e2c589f8817f02fc4fc469f8aaa27da2aec55d13ed187e30f89fa818303044fc42c5858a2822176c23b05d90b2e1658a0885930b2450440bd817a27e22adc55b13ed1a563cd8a0683cb1e6450341bf83ca06fa349c1a10d271af44fe468f899e27da346c7a714111a2e3e5892e8d1311fc344c4830d132854344ca110d1325444bf436388420d8e1b189fe8d0f24d44dc45b1941616c649185b18b62249a342c23b0fd9125610f8495845612564ff8495931e28520fbc9fd03ef0dc40fbc3e703ef12540fb468392021a0e4818a188b67282c2d9c7cb0b6722c449141bf837e16ca2b3c9fb0acf0e3c31043838706159a1b4c23f06d10b0628482c18a0e0b02139c273159d16662cc8c608d031664631467f8b32319233eccb9197919b665c8cbe8cd332e465d466799c2339232fcce119cd19766708ce28b2f165c67a465b8b2e33da32bc59719e5164e2c98db4865f0cbc6ed45918b22380a2c7c58f1c2516362c68e1a8b07160c72045618ac239222c2c5851cb519562cc8c668c97166463446419972330231dccb91985186e65c8cc48c233384674460f99c233aa306cce119d9182e2cb8cf88c13165c67d46078b2636da302c5931b71180e1978ddc8c030cbc6ef45ff8b2238122fdc58f1c2917d62c68e1c8be7166463545f18b2e33f22f7c5851cb9003e0078be28bdb160c72145eb8ac2392a00ac01517fd0dfe1bf89fa8bd318fc2f4c6330409179e1b685e7824a054a1e1c0f30787040c101438387860e0e1c18a108bcb260c50845e38746178e1d2820280ab01542f1c33503d117863b985e191c6220210bc4f1042d177e1dd85df875a25f22eeca0b0bbb239c2eec69b1245176e2e68a0a8ba301ec0e84407880e28422e7c5db0b9f171410242818502282a2e6c8e70b9b169449145c38d4218622dec923141516de23a855085c30b844fe45b5843e0962112c21f044b08942daca150b6b27f42dac95513d916ce07e82048b63229423a4461942a118620889fe87970f2c230c46113e116be22f85af942a16be2d4837888270364209c0dd08350a5614a8a08804f104c013c02703a116b624d89fa8b5701cc0f442c388be0b0e50a82c387960b0e2d489ec852b0b1414ac295058516a611685a98ea627f22d3ca110b4f0ddc20045a58d3e282a159c81713750aae15582b38566285a2d0c4f70b4319cc2d0c66f0b43175c1c3459f93f2167e046859f80e602f217bc4cb05ef133c17bc9fb05ef03ec17b459d8702281a2acc55913ed166e3178676861f22b4187c281061f27ec17bc18d02990ab604d81e8854f0e3c37d427596c22da200ac015001f0ab4007c00f04eb2ed45e0427384ea09ce13982a785ea0a9e54882a7951e0a9e17b82a795422892007c2a7001f003c187c30d061f2dcc187cb71061f0c3c2cdcb890b3729145c545999416166662f85998d3e31722cbc5970b3327fc2ccc5990b3728042cdccf10b37089467745978b2e166e50a859b99e2166e3a68cee8b3333c42ccc4e319dd165e6788597846633ba2c9cdb10b2708ec6d9432f865e164e5048593902e3762197c593065f27e4197cdd9065f0cbc6eb45939bb2164e4148dd68b2337fc2c8c0071c01163e708858f9416163e1408e0e8b1b385c2c6c0091c31161672b85859cb216162c28587932e27fa2c2ce590b0b108472b45839c7a160e2c18585942216161d98e3e8b0738f42c1ce3f126d158672285619c8e15862b08567879628522b0c5610acf159c508458183360742063c0c7143115fe2fd8a1882530e0c094c955069d048609481218242285a2b8cd350ae334dc2b8c7930ae31e4450c456d8df227f22b5c9ff0ad715dc2b5c6b3083515a600281ec835f1abc0d7c1af13f9159e72285678786391a2b2ce6b1cd9158e1e084088ac339142b0c3831c8d157e508855f878e101210cc21913fd046e2ac89f6822f046c08bc117142d0a161428a16825b0474096c12d0405155e53f892c8aa7081c50c45519416154645685248a4f149c50a454f9696153e2a48b4c8a9b2f9c2a6c5ef17d114be505852f85021492296c9f70a571504295c4bf0ab114a61118529843e14a61128529942a14a64fe852792aa148a1bcca1506f30f2c29142bd915a27ea140c8af05030de4508427984f20a061408a168413082415e45259256282a291c9ef14290f4e3bb83d289bf066c26f452181f6074a144cd2305131dec692427d9a6a09f669b827d84fa0a261448a168313062450b44b98972) (ReplayFast.packedGroup 6 0x215a011c02302611d9e2e087678bae11d22dbc5cb0b6f16ec2db40f581ea1d9e07786ae874303641d046c581fe1b120c4c8ad03130a040c4c0fb031313740c4c3f10313054c0c4c03303111d9627581f08ec712ac3b1ca7509591d864aa856c8ebb236c3aec6370ce51d360ea874d82a61d3601583aa8e8f281c3a3c4cd0e8f1dac0f24743833a074a39fc1db13fd1cf623a86da8e77234c10244698a0e11a239cc2050e731ac439cc62f0d791cc6257873183520f6a392c2050e4b11d4392c9510a451c8e08386768e430994254444b8a0e112a38fc05303f11c7607d81d68e370dd438dc36f04051c667148719920a389a389c4750a0117b60df84f28243281c090c76b024322ac090c4cd0bd9045e08b81218242080a388c63704091c3e0c6825c8e17049410147098a6a07b237dcd490df7351437dc67f0df51c1e2a28a188dfb225c37ec95113111bee6af86fb9ab61bee6ba86fb9ae21bee32a86fb8c961bee6d286fb9b461bee34086fb8cbe1bee6f9865a88c31ca4230c73708c118ee31d89fa8df3282c37cc8970df3149437cc1b50d851bde20686f7882e1bd650a86f58e5e27fa31dc4eb02a517ce26681e48bdb1f140f245eb9aa635ba2f0cd531ad516666948d3a84c7098c6a043119a52350213bc31104ed0c2664585f285fb0bf4184458d99160c2217dc2fb18e5160e6038c208ac3301c613431997b62fb2189cbdb17e50be618982f885230a4417c42678c76098e131826784ce0c6618c84498bda0bf62f582fd8b320bf617e84498b1a11262c1831b8ac20c6e224831b86260c6a2dac8a30bc10c4e1498312841716d450042098412082a185c209061509d610482748dd30824374463b841218ea131c20904c5099e10482668633082418c45ed841217b22f5c2090bd51666104859885fb082417e458d841216322c1c2090b051586104856088930824224431b84120c6a189c209062509ce10482728527082414946f38eba2142377c84f0f191b264b786c88d8f26944d14297934a1b1a13ac275052d1ba613a8b7a86170c2c374427384e62dda105c20b16ed1ba61058b7c8527082c14945ef8bde399a373c5ef1cc909be717826e8ccf38b413744298852389232dc65b1c490f8e1f186668d030f8c6f542999af60a6232bcd7b0cad19fe6bc86568cfb35346b1466d9a96358a30dcd4d1ac9002e0058d328c0b186c69943398c0a0ce2306c6050c19180e301860c8cd3320c64d459799063272108cc33042110f66198596802b005460c4317802a305a186c30d062d0a5e14b843c84e709cc5b2420b84162d9232ece691cd90bd655082f488672a842194427884e388a19dc33b0cb9199e19d8dec8cbf0cec6f3432f865e379232ec32f1bd1082e1058b5084eb082c13a4273841609ca2f7ce530bdd1616728858484df38d413742719c6609c2214cdf90851196e6fb842887c736a41f142999b1e0a6232bcd8d05310d066c583408cab36241a0433f9b0e0cfa325cd85067d0cf66c1833c8c83360419e463b8c7634f2131c2631a5518ee1318d268017344c005461b9a22002a136cd0f04d91846686826c84d7342c135460f9a1209aa134cd0704d1099e307826684ef340c133426384ee098a307c2771a090ce666f83388c1b337419c433799b60cda305ccd9066d0cb666b832c8c133354196432999a60ca2303ccd106510c6630383188623333418c427784ee0c42303c277199d181665b861a8c0732d430d4601996618ea2ffccb10c7517ee65786408beb32b432045f3995619b22f8cca90cd917b62f6867c8613329433e427784ee0c222f6cca704ef09dc64445eb991a09de13b8c708b3309dc63a4211989208422cbcc4b04210c1e62383068b273114183430598860c122c8cc4106090bfe61f82fe8b1f30f417f42fd8b1e0bf217dcc3905f909de13b82fa8b1f30ec13bc277183d1636611827784ee30122c1cc0904ef09dc5f5456197de09de13b8bd8889309dc5ee4325977e0c9218fcbbd063d0c6e224831a85f32ee418d427784ee0be2224c27717750c5e5cc8316887b2e5c18b4315972a0c5221ccb9306290c4e21c831285232e3c189427784ee0a4221ccb9104ef09dc5ba429384ee2de213ac29304e90c2e185827484ef2d8c13bc277169d09ce13b8b52841309cc10443439ce20d0a21ace7306850bd654782f488672a4417a426f84de17aa138c2710ac109be13785ec84e309c42c14429885217d2213c4270b1910a621485fa884f109c2c74429885210e2213c427086510a66fe85fe884f37ec2c843e3884e180219dc3e30c050cbe19d832e884f10f421343e3886a10a219dc33b07c510f621e8dca886b10d46e4433b8676371a21ec597087910d62c9844886770cec21a45979b5e18122c9cdad0c0d0cee6d5859284c7340413143398c1a17c219bc60f0c110cb6308860a8653197c32d43198cce165a188c6570623332c32e4309994619a2108c2110be50c1e19d864a860b0ce432a42ff866e19fa17ec32d0d010bee2cc82fb986e0ca217ccbb706310a465c683108417082c184427784ee0c1a105c20b052109de17c8304841709dc10542f985fe0be658482f985fa0be656682fa85eb0be417ac2f51549161e21085868dc739bc371ce7306850dae3b4825883ef0dac0fb43fb87f628422f0c5d70bc117362e68a0a8473))) (q (q (ReplayFast.packedGroup 6 0xc36508830d8b4e0c361818878853726544dd41a7834e0a6e34989fe802b003c00ac317002b300c00acc01002b005414dcbe7053729245f442758f0a09d613a829b97160a6e5c4829b85360c322abcd7d0aaf155c6bf48919c4222464278e1e801f003c405cbd7101717645ea401597f20052186c6e9061917de5f485f78bee2f9a3cdc79b1017202c503488f9416239a446c4bf1431222e1db8872911327ec444c4cb1113172430c488788261572442c153110b28d40aa48838136220e2bb888383d2220e11e83ec91031cbc3b4487f92aa179243eca57081121ee5a5887b81062d3243cc30103d1085e10b89fe8f7f020c272467983b619e63df86788103020443cc08503d121de394876890eb10cc43ac48d05e921ce081835586ea0d52438c58305f521be03b81ca90db00740fa405180a20a82435c4b710d7294416248698e3621a6275878890cf099416048658d8221964ea84c88e4b1c9450a486396e6218e2bb8b708f870ea4070c6cd01c3038435e40e381be038e071841a8e8f281c3a3c7c30e8d1a26505868989061a265088689912e1a22428c85113fd217602b817890a30ea435e46af8f5e1aba427c8eb14152136476884d83b621362e087b4907b0f7c41ec1b905c520ce1958a088b5308cc2d4482d90862862415c3c705c50dce28283738ba619ba1b6c37306d920a62d988298d32282a413c16504051d0e2f1835a8d03142c340c9cb10b103de07b8742856f352415bcd5f056f195c15bc7c5056f37bc15bcd45056f206415bcd5b056f35a415bcd67056f35dc15bc2b70d031954340c2030d033694340c2870d0120666f78818904b099435248239a6e208e52a8d3490432804410c481103f08ac12b4815843e095a3cbcc6d0f2f1a4c63746819a7e1a0634087979aae1e5e32d87979ae61e5a2b7cb730adf15bc5b847a18c0e1e8661287a18be21e863d08c8e866b378419acde306670cd4199c33303d11ff63e287fd8ffa20566f788159a9220566af88158cae205640f8815851620566b48815902a359a40fcdef103f1ff440cc7c50df5205615b82028aaf35a42abca591acd063e505818f831e155e47885578aae16c2407ca15101f0814407c475101f258c291480d91e20de2405cd2310171dd469248059146200e3b986a485470a84151ca51054520066b488019ace200615c8801855e285a1b6c36d04051ffe07d81ca8ffb367c3fec7d31b3906d60da85008e731ce44ff41b5836a0ed23fdc8530a211fe644d87f9914a0812141cd3705070a0c69a47f786421fde27880be8feb08f427845898a12162640e85888fe71b444dc47f190a614323f7c3b105d9124e219849389260bd23f6c4f1018116262c484848187030c3f6c4850fdb008419040c18186030651c80c08fd708143f5c4750fd7226c29247e993f61fa631187e98c321fa6452838e8c3b188c30eca7f0c391f9e42985008fcb11d429247e39086083205dc81d0177205c05dc81b017702ec504432186421f8e19381e88fc3264c3f0c98b0f4908b624a822d845a1eaa3efcd690fbf0adc6b347dd8426178a3edcc7b19251f660b885d28faf08f40f647d5847e0f0a3e7c1050f9f1414337464793fe191e0c38647847e191e32387cf82ca0f0a2dac0070b6912d644b84b592b612d23e6c7710d091f264c789be8f8b37843e2c8451bc51efe2f487bf93fe1efe0cd821880eb01d416441718a1205c60b8866e8f7712544df47b987220ed23dbc5e90cf11ed646c87b591da08123d9c9510d8116a62d48a148f5f17f43d742b59ad20ad615a8d668f630e0c0fa47ad8f5a07b21d0cbe9074304b45f3428b9a8a0a2e6ad828b9aee0a2e32a828b9b4a0a2e340828b8cb60a2e6f9828b8cbe0a2e6d1828b8c960a2e6b8828b9ae60a2e6b4828b9ace0a2e6ab828b856a0a2e69f828b83d20a2e69b828b851634d20bec17d07411ebe2fb82048f5b0e443d6c953076906860d087ad83361b5a3d5c1a10f57066c20d47a98cce1e9e71487a78bc6389a3d2ca150f4b088c4ff415993fe05660d1815982b208623d1c26509551e862c78c768f3f096c3cfca4f04a91e7633386e685d727fc175c1a705d51e6650487999afe1e663cc879b9a461e6e1328d2482bb30740aec15d18351e6669687998caa1e666a287999b4a1e666ad87998d021e666b887998cb61e5e32587979be61e5e6d1865e8c8b1cbc322c4f90c8b27fc322c23705c50d5613083548c871914321c64304090bb612f82ec8f270e443b5458b93f2162e282858a8f231f0442a478f8722216a3c6c04f054101161528045808a0a7a3bfc8ad0efd1e2e1198a1480a73074029c5e9183500664fe8019883200660cd801989ce00660ea8019876e00661dc801989d600660fc801985c6006600c805380a607a23c4c68f0f13132c0a74787849e0d1a3c2cac90f0b1a3c56547838a7a07b23c0ce290f03114c713477f85021dfe455877f829a1dfe01e8a068ec712fc3b1c4b30ec702d43b1428597d20a160938be6835727fc0d5c159035706ac10d427b84f60a123bdc4cd0d3d0e4641c8390810f156c041c0870107020c0f441318f8204c642b8131827a24ba097c12f02611c4633b87118b361c4227dc4fb0ef70e1c33a477789961a7a3b7cb730edf02645b842879a6e0a1e1438d348edb07d43b6c06d03f11dae42d876b9516) (ReplayFast.packedGroup 6 0x25b62b481f492d7045450c46af8d5e27f24b4c5a512d306341a349678436259e044849e92bf08644afc063043525666a889599046353a4abc3cb080925362c389ba9297066428549498792252618084048feb145c3fac7f513f9251e0d98524927f202449fc98d137524f64ff893d830a24f64c98850927727e449dc51912770c8449dc327127701cc3f6493993f624e62668939899e24e6503893786ee053237ac40f0deb106437a48338a0a20ca497c3a90ce122ee50a88bb8d0622ee50c88bb907e1b2a40fc47f103d22be2f489268ebf22ac2de442793ee109e2a3855a82eb05d44ff407d8ebe01f2137c42704dd003e0078c149077003c609427584ea22ba41bc837107720ec50c4647830a191a3fbc7f713f1006620b80188b6f29f42db488391762802047c08f110520ce41989f88f9f03ec3e747d98b4a1f62322c7370c891d8e3b189f68df31be4508492d8d36282a231c463140124ae24083dc88cb1194500482988f220a23f7c3030fdd0f162d483c4903324dc40c488b8732222a442c88513f505c62d28170818303044fc4415882a1152494c1af0431159e4788566924f27fc493c223124f104410c461d8c3a27ea492c8ad0d451cee470873a9247263c20d45999aae16666ac85998b323542350c6a114010f5e41a83d68d431a841a3491f914e247e21b891f8b0e26fa48eca01123b1ca436f491393f6244e0c6891381f60532488c9f71223133434f47dd8fba114a43fc87f1421243e636890f834e31ba3f6c7ed13f11d963b289fc918324dc460c93503a516666a785999046166211ac383046b145c11ac16f046b27f411ac1ed046b066c11ac235118121b6010886c921b1424486c0570cdd242e2ec81d2920f368c32d46c581f6074a0dac9fd036b25540dac6c50d9905d60da8175876a05d61d4817592a605d247ec08f055923d611f85e891e70d04479c65b11e7368c082c64b020b0cfc082c5571ad903f608280fd81f611a2077c0ef01fb03f433b48ef82c20d623b0c66f0ec3292c33d464d8c9a1d862ec876183a61d860d38761833623b2366c76113f905d6366817581c205d2476c9ff11db263c35e42a1940e0a8615482a1854223b613288ed899e129a475c7b511d70814475c98b137d237e2ec84e691bb282c46ec7cb0b79007600e81e8839b06ec0e6c1cd0a4506c60d888dd8322081246dcc0b11b7303446dcc0111b70a1418c48d9903626ea46bc18d04a901ae036806b80d60d6a214c5090853015c214c66f0bad011e2008047808e10221f1c8e714150ece1d983e3926a102219dc67f067735d419dc6550677369419dcd710677192c19dcda306770f8c19dcd6d0677190419dcda106770cec214c42911af37bc6f9405980b2235e02f848a813b2dcc04ecb71013b15bc04ec09d13fd0d660298359917e0d62438c60710e30ca4438ccc910e31634438c7db10e122ce6f888b3884e38aa18fc31f116523560b2821480b7016c23847db983a1f6e31c8c1a8f2f182c3cbc3370f2f33243cbc5f50f2f1e5c3ed465b9b4a196e1f1865b8cbe196a469c8e714150bbe50382ef94120bbe13282ee892f125c469c0db0ab921be080886e919f0a04467c68f029923360ce82e291970f8c465c33b0cb737cc32d48c997d223263d78be6918f2854463c98f0f7123161958454918725644c448c18a7207d245fcc1d117f306c45fc639117f05944ff48bd81b21572417c9fd105f1ae4417ca850b711fd62d487f5892a1fd610f87f5878a1fd64ff87f5858e1fd620983ec8e7306840fa40ed81ce03b607687aa889f16a4227c495089f087c227c739089f113c4ff47418fea07b22bcc9ff0af3224c2bcc9950af31af42bcc82f0af31d042bcc5791431035e0978be681a3034406bc0d70cdd22ee24a82588ad314e42b448b9843e09722b4c54b0ad315a404148b78f96282a3e9c7d3141522d639488b58e5e22d64fe88918782285203ec0e900fb19bc03ec67700fb02e450c4029805201f240cc28110330fe4257449b893627ea405c69b14151ff64c783b48f33239c3ccc4750f3324c43e4477b8ef627da085c10b10dd0ade6e282b791220ada3c2cdc50f0b224440c46fb91221bee6e286fa88932244224cdc50ff910f6448843d9b8a1e62145cdc505172244145433b9b8a0cea133c80b04cf1e14133431b90160c6e3c284488423202c108c7850635005600a8210864b005421e42098f0a0822185c785061509ce3c2827285271e14149431390160c4a17cc78505f109d613a83248dd31e1437442639016098e3c2826287c737141f14429912210a218cc80b0631196e448865a884f2244213465f9b8a197a197cdc5065d0bf640582fd8f0a0bf2459c80b17bd22be4058be0801f003c5fd48a981b205d60ba81ec914f24dc453c3b3142122961c188a587d61b0a1c4c233071328541c4c73707131cbc1c4c9fd07130e244ff489f875227fa3f2ca0b0fcb239c3f2489d8b4a19da44aca11112b25741a248938c6a224e3148a1890671424419c507106720cc2424879870621e64aa835a87570fb43c7407d80fa0eaa349c69313ed20be4ff882f8d9a20be54186d68d27132c34f442d8a2e10b60f6842d92ba10b22f0c16d0bc303ac2f0c1ed0bc320bc50c455593ee15562658554867b16a435e43178c820c5e19e83178aae1782012c0250405)) (q (ReplayFast.packedGroup 6 0x76e1d681db9422076e0e081db8772076e0e481db8776076e2d281db8482076e50581db895e076e45681db93f6076e0c681da848713c415e41db9416076e2e981db9422076e25781db9142076e4fc81db8662076e39881db868a076e12181db942a076e1a881db8cf2076e05e81db8a12076e0ed84608cf313c433cc9ff0cf31c4447342439422090e25782439142090e398824391ce090e3888242857b106424f4243915e19da025c3ad00970eec025c04b048727ec121ca0b04872844121c8ad095d012e01e804b9402012e0258243831a090e2d282438392090e2e982439066090e337888e80970eb4025ca110097071c025c3bb0097282c025c6a30097121c025c8ad0097012c5034237857a08de01e8237877608de11b82438d42285211bc3bb046f0eb411bca11046f00f411bca01046f0af411bc78b046f27ec11bca0b046f0d1411bc2370487071c121c6a304872554121c8a1048727f4121c86504871414121c5d30487090c33cc2550cf3095c33cc5a50cf3087c39f4243838e090e1d682439422090e3c5824393f6090e01e82439402090e15e82439416090e1dd8243868a090e11b82438d46090e4aa824393fa090e43282438ba6090e28282439142090e21582438f6e090e2d28243848619e23dbc7b713f521965008865831a1eda350c6a110cb1b4c2e9478b875a1e2e508878b87761e2e351878b915a282a350ca010d4311fc350c4630d43207c22642bd857a1a864fd86a1875a1a8650886a187761a8625786a1915a282a15ec03d057b280415ec3ad057b070415ec3b9057b0edc15ec3bb057b1e2c15ec2bd0d430d14350c55b0d431b74350c6d30ba50af650582bd868a0af61c182bd831a0af612682bd84820af62d282bd93fa0af617182bd83ea0af627582bd80120af635082bd942a0af620682bd91ce0af615e88658df221961f7886586fa166a350c0090d432844350c6fd0d430fbc350c37d0d431a8436947b794221ede50587b78efe1a8a3c5c1c70f170eb43c5c3bb0f1708e43c5c69f0f171e2c3dbc14d0f6f185c351478b875a1e2e40c8a108d43041c350c89d11cd185643288568b9f0e245034237940208de37e823792b608de11b8a1489af1f1c42a420d93ae08364ea820d841a1a0a23dc55b08f705bc1a244618f6e086a11bc81f13f904be4fe812f85c604be275812f825e188201ec3ad007b284401ec3bb007b12bc01ec03d046f22b4505403d877600f61d6803d839200f6230803d93f600f623d803d838200f601e823787b608de1c18237933608de171823793fa08de1db823789d608de004823789ae08de0c182378b4a08de3988237846e173e2e786158c2a1a8641986788c2b25a44fd44d787de282a23dc3ad08f7284423dc1c708f711ec26bc04b140d11ee1d6847b942211ee1dd847b895e11ee4558a0a88c30eb4230ca1108c32064230c1c708c31e1c230c46108f727ec23dc239029911861dd8461875a11865088461895e11864568a0a857b086415ec49f057b00a415ec01d08f500f6505803d807a0af650382bd875a0af61dd8486807b282c01ec2bd007b070401ec237007b00f4230c46109af16a426bc69b0ed1118610c84618e5211863b484618d36282a01ec461007b0edc01ec029007b0eb401ec1c7007b0eec01eca0b007b12bc01eca11007b00f41f84461857a118611b8461875a11860e384618776118623084d78ed2135e26b86158d2e27ea26bc5a509af284426bc4af09af18540254461942211862d484618e6e118650a846188fe118643c83da857b0eb415eca11057b071c15ec347057b169415ec2bd009727ec025c8191345007602e801d8096007215ec6a1141508de11b82bd940e0af61d682bd87760af62438a0a846f0eb411bca11046f0af411bc787046f071c11bc3b7046f0eec11bc461046f08dc26bc9fd09af135c3c5c7690f171bdc3c5c3890f17282c3c5c8ad095d135e34d8a0a88c30af4230c78708c3135c230c42b08c32854230c41108c327fc230c78b08c311844cbc91d132f1da44cbc4f514151e1e2d287868f1727f43c5c40d0f170eb43c5ca110f17071c3c5c3b70f170eec3c5c3890f17282c3c5c8ad095d135e4cb84d789ae1e2a15ec2bd14150e264fd838989d6221215ec99f057b1a6c15ec3890ed100f6508803d895e00f601e82bc934700f40a6499f875a267e215899f9346267e37b899f88c2267e4fe899f8382267e1db899f8776267e4cf89a593f6269627589a589de0b8a4cfc3ad133d268e3b489a38dbe268e2d2825c8ea70f6c3a9c383134108de508823792aa0f6a119c237046708cc3a9c9fd0ea71d4c50a49a193fa268604381f4933f28444cfc3bb133f12bc4cfc8ad141524de4fd8937806a24da426c057109b1424426c84d133f10a44cec3a90ce5135e12484d789ae26764cb899d93fe26763a9899d846e27f24b9c9730259266e122899b8b4a266e1c482e691bb2374503499784921b7a41cca1510730fb441cc953107320e42884991878618ea39dca0b0e7723e439dc4750e771cec4c8c8a10b79261e47389be8f3b28543cec65d0f3b1c643ce4985833626162c089838ba216aa4c0ca09130301e44c0c08b10d525fe46b8a0091c7238c33b497d93ee25f628b855a92e700243d7497193f625c60a7897182aa25c6079836c92df120c4b7c4671415) (q (ReplayFast.packedGroup 6 0xbf2302c2890c090bee48782fa802b0054334c90f0cd1165e4878597802a165a509c90f18ed283e1448d2c941b266c6d0400f801e30b213ac27517ed28160078c2e9407243c63d49f5921e31fa4f8c2891a5d27be1448d3093db266c6d1494b9336369243ec27517e91e76718879c880f21f4203457d96e615f63b7857c82d705ec0b541998a1606660cc85bc89d31694274c94b0b9906660cc84e893d735244f5c61b08c1256628480bc8df7175c37dc5c1040911864cd84619a9211866a284619ac211866ba84618caa118614c84618cb6118637d84619b4611864ac846093d30f0417149e789d61c7a4eeca0713bb35444eec2870559170e2e189fa9307260c0e849db89c6168a38fc71f05c5273e6f789cf8f8a23ca43ac01510eb09d443ac00f10eb0a2443acbb510eb243c43acc2d10eb164c43acc7f10eb325c43ac6e910eb10e443ac31f10eb2fdc43acc0f10eb30a443ac59110eb31ec43acc9310eb180443ac60b10eb184443acd3110eb2fc443acc0b10eb309443ac58f10eb31dc43acc8f10eb17ec43ac60910eb183c43acd2f10eb208c43ac66910eb183443ac00b10eb19f443ac20910eb0a4443ac31910eb160c43ac2fb10eb0c2443ac60710eb09a443acd2d10eb351443acd5b10eb35dc43ac29910eb23cc43acd5710eb34fc43ac31110eb15c443ac27710eb21d418d40d781ae2fa24e6cd3f139b355c479c99b11e517ae50085eb831a096a18bc5eb062d0e161c2897c936f09d44dbcbb5136f243c4dbc289136f266c4dbcbf5136f303c4dbcc29136f16444dbcc7b136f324c4dbc5f5136f0c2c4dbc439136f0c7c4dbcbf1136f302c4dbcc25136f163c4dbcc77136f323c4dbc5f1136f0cb44dbc60f136f34bc4dbc9ff136f33244dbc76f136f181c4dbc209136f09a44dbc291136f34b44dbc319136f35144dbc583136f356c4dbc2fb136f35dc4dbc58d136f0a644dbc277136f0c444dbcd5711e735cc47949b393fe26ce0d2879b93fe1e6e046849e8b5714242d5c5070b5724ec504433f850e0cfe141833f87860cfe2d581ca855b09d4156c015055b003c156c90f055b0a24156c99b055b30b4156c593055b31fc156cc97055b165c156c60d055b1814156cc03055b2fdc156cc0f055b30a4156c591055b31ec156cc93055b1804156c60b055b1844156cd31055b19f4156c313055b302c156cc25055b163c156cc77055b323c156c5fb055b1824156c60f055b34bc156cd49055b357c156c9fb055b0a9c156c607055b09a4156cd2d055b3514156cd5b055b35dc156c299055b20ec156cd3f055b155c156cd57067d0a9e487879a8527239c46c409d854e27f200fc293003f082400fc2f5003f2dcc00fcb71003f027400fc01f055b0ab44fc483b84ea20ee007883b802a20ee4cd883b851220ee487883b8cd220ee616883b8b2620ee63f883b992e20ee306883b8c0a20ee336883b980620ee5fb883b981e20ee614883b8b2220ee63d883b992620ee300883b8c1620ee308883b9a6220ee6a3883b9abe20ee32b883b93f620ee189883b981620ee612883b8b1e20ee63b883b991e20ee2fd883b8c1220ee307883b9a5e20ee6a1883b9ab620ee6bb883b8caa20ee32d883b9b4620ee325883b9ae620ee6ab883b9a7e20ee696883b84d220ee303879b8be21e6e184879b993e1e6e17d879b850a0c9618c858285470a8c503415d8a4a05760788474802b003c00ac325002b00540aec7db13fd00560078015864a005600a815d82ba30d2007c275001f003c3cdcbf50f371e6c41dc9fd107720ec4d9c28518011e6e13a879b801e1e6e5fa879b90761e6e2a68c0285131e6c144c28914110c966168324936315a40f846138c2626c6347814c935b12044d6c525135b273450a4275976a09d24d3c30b134f10e44d3c315134f2e244d3c76f041126564fb89958a2e1392491c80912f922ce4ff88b38e8a248a0b5c16b03d90f5e6f083d787ae378a2bec57d13fd208e6a488239abe208e6b088239a9e208e4118d429163197c458c32f116337cc45947a5932a1e964c687a486ff27ec1bfc8b106ff1a641bfc5c706fd26963c589a5850217722d5c07b0b55239647285bc934712544d1c98f1347161c3a1c7431429241e42789078726241e33789078a0e282219fcd71067f35b419fc341067f0cfc483499f88460872084c9ff0213074c084c98502131744084c4f102130f0c084c423093d03e608480f981f219da078c66f01e303c4339499b9b3e266e3e98d9c932f059410c48af8b5222be24a83b490f30e0c1da478b86ee1e2a432c2ab063920564538815875a26e22cec5a50b3b0ddc2ce47f38bb21fce3f981ca8ffb2094164478b8f16282a3dbca150f6f1d143fe47a193f61e860a687a194161e861bb878b8f96281a39fc3830e7f0a0439fc979081101d603a84ba8d4319e4350ca730e2119e633986798cde19e60cb83a8899f27dc267c4cf0d3d136626c89f68933169424cc69b04a9118669f84618c9611866ae8d70885b0a04216c97b08010eee397849886a3205450043458d361da211bc8d305a5012e4ff804b998e012e3ed87a0807b00f4025c3ad0097071c025ca110097012c11bc9fb046f08e411bc8190299076e11581db885a27f2025c3ad00972844025c3bb009712bc025c8ad141500f611b803d807a012e500804b8096) (ReplayFast.packedGroup 6 0x273c514c2fb1453355c514c583145334fc514c31914530a0c514ca29052117ae4fd85eb940217ae0c685eb8bd629c60ec888494df263c4e14a6d89c229b648a88388eaf1f4c1624115822a1d5a535c93114d70d5c350483d8d3620f6473883d907a1da23eac98f0fab0b1c3eac3670fab16243eac7d5039520f6397883d93fe20f6271883d8e6e20f627c883d93fa20f60ea883d83a220f62ec883d820620f641e8a6b923e29ae33b8a6b932e13aa534c81714d31f1c42a427d82be09f60b1827d84fa28ea533ca0914cf35fc533c80108c125ce5f4897392e62f9a08bcd69022f359c08bc7df022f0ae408bc2af022d299645f83a080df1ba4037c43900df0c7c037c27500df303c037cc2b00df1644037ca0300df324c037c5f500df1f14037cdef00df0824037c9b700df0a44037c8bf00df080c037c31900df01bc532cd351475298e6648a638cfa298e6018a6393f6298e4db8a6393d6298e3ef83a094c30c6451d4a5f884613aa145cd7f0517195c145c7a70517199c145ca0905170cd41454a5d88720c7a353c6e70ac91a2e3e5868b8d161a9e0dd86a78d4e2976538869494b70ad42304a45948a282a401c10310070f0c401c4eb10070f3c171456f861615ba3eac5d90cdd15ee0b287d4864b069c192c4f911d909be6a2826f802a09be301826f801e09be2c9826f93ea09be64b826f8bfe09be305826f801609be6a4826f8c3609be718826f941609be230826f84de0c96333832584ee0c963c083258b1a0c962fb8325864a0bea2b9c81709ad15c65038571998e15c643e8571981e15c6502857193fe15c63ed8571985215c6183857193ea15c664b85718bfe15c630585718c2215c64f78571861615c621c8571863e15c65f88571981615c66128571860a15c65018571992615c62fa85718c1215c6307857193e215c64118571802a15c630185718c0a15c66a785718cfa15c6025857184d215c650785719a8a15c651985719ab615c613b85719aee15c62c68571853215c617d85718b0615c618c8571852215c6104857196e615c65b885718af615c62b985708ca31af4328c8510ca3194440145a393fe168e4c785a392622142125c4e30497092c2d14a598c7a2862145ca3905170a2c1014a299452082252aca210631294e5118c8e8cd3283c334c9f10cd129465c589b6872f0e741cbc39709d529364d48a4d93a2216a14dc8090535292e50a86cb87221b2a51dc5611477163c51dca131477323c51dc5f114770cb451dc7851477183c51d4a49903a29261908a4980061e3a365ca150d971404365c6cb14932634524c96503d90f5e19a83d780060f5a2b7c4390adf0c542b7cb8b0adf15bc1044a4785220c62494c92913fd29164558a458f961772311c8090c4726344e04619831a096207fc9fb01ff186407fc62301ff03fc3fc486d89aa1a7a34bc6971101017602e886d90da07a2197c78b065d00fe204803f807e100a3cec79d141528e66bf8a39941228e60348a398fbe28e63d38a3894872d2c521c569169929061cb8a41873a18ea51ac583146b09a451ac2fb146b283c51ac58d146b351451ac277146928fe1e48a3f8602100a51dc9f1147709a451dcd431477283c51dcd5b147734fc51dcd77147528f610a8a3d805a127a51dcd57139d17b62f685228faf27fc3ebc4f10fad28e62308666946f0e0c1714a359ac228ce1888a339aba28ce1448a339aee28ce14c88f2945f073c2b647d7842e1f5e01682148afb2dc42beca290afb15f43eb4a2d8afa07b2515c5f5145717ec515cca11457323c515c54d1457284c515c319145715842c74a278c1e27c2321cc1d0c87190c60d4571940e15c66a785718ae2289a514cb73145323f45b84a279ab627324f5cc0313d727ec4f5cc2513d7163c4f5ca1313d7323c4f5c5fb13d70a9c4f5c60913d7181c4f5c60f13d709a44f5c9f113d7283c4f5490f84d2243a512c8171371266e60e899b9836266e0b1899a9447163c5094a2184120a42477cc1d11df23bc60d4a1f9696287e2a58b4c943b0f042014a1b84d2283a4cdc15f142d243e5078460889b1254226c223089921c643e8871981e21c650288718b2621c64fa8871861621c621c8871863e21c65f88871981621c661588718b2221c65018871993221c62cb88718bfe21c619c88718c0a21c66a88871940e21c64ff8871999221c63b788718c1621c610488718c2221c6148887193de21c618c88718cfa21c62b088718cfe21c62c78871942621c664a88718bea21c630488718c1e21c64f888719a9221c623088719abe21c650788719aea21c613488718caa21c630388718cb621c62f8887193da21c664888718c9621c617d88719ae221c62c188719ab621c660d88719a8621c60b1827c87670f041d9465f8ad21d92197c2810b7909be188826f9aba09be144826f9ae209be082826f9ada09be4f6826f8c8209be32f826f941a09be6f9826f865e09be6f8826e871f0e3c312426f9c6209ba2ccca110b3322b4257404b921e012a144c2890b310c7e5da831e8cb7266c32d433b93360cea3c2c90f10e10ade4cd82b68cd3266c3c2443d933610f2145c99b0515099e4878267976a099e14482668637243c18dcbb5063508465da821085f32ed417c4291976a0a42005c2890015098e4878263976a098a188c28906210bf65da82fd921e))))) (q (q (q (ReplayFast.packedGroup 6 0x2061b780818e3e02061ea808183e602060a78081844e0206114808181021c1e01d88008a7f2d2c29fcb4d0a7f14fc3834ab9914e2ae64ff8ab987522ae63388ab98a0e2ae65048ab986562ae62828ab98a122ae650a8ab983a22ae605e8ab9936a2ae64d58ab992662ae63c785778aee0682555c92f15572a94555ca9d15571dfc555c47f15572aac4984ab79086215a559c56f156729d4559cb4b15672d34559c5390f1d2aae50a8aab94162aae5558ab395662ade16c8ab78a5a2ab63b38aad922e2ab63378aad89fe2ab2559c8a715671d9c559c9fd156724a4559c21f1567066c559ca9715672464559c85513692a5e33b8a978e222a5a555ca0b15572854555c47515571d9c555c9ff15570ea4555c59b15572464555c9b5155726ac555c9331557217c555c3911557277c070492f9416239a494c9fd1253087c494c4191253105c494c0191253066c494c98512530f0c494c3d506951dfe552877f953a1dfe23f877f942a1dfe505877f926a1dfe43f877f89de1dfe243877f8d461dfe503877f8ba61dfe54e877f94161dfe344877f91ce1dfe450877f88fe1dfe50a877f8da61dfe55a877f92521dfe0e2877f925e1dfe2d2877e925f069c497c9fd125f19dc497c711125f13b4497c107125f27fc497ca09125f0814497c2e1125f222c497c00909d524a654e8929941624a623f8929942a24a60d3892993fa24a63448929807a24a60eb892981e624a60818929820224a6494892f8d2224be34e892f924224be555892f848e24be10f892e9557069c555c9f715570d2c555c1f515571a7c555c55b1557080c555c53f155714e4555c8551557215c555c4bf15570024555c83f15570e44555c20515572864555c15715570434555c4f7095124a60d38929953a24a601e892993fa24a60eb8929820624a633b89298e2224a655589298bd224a64ff8929848e24a65598928956b245c55ac72308e92ace20b8ab389d60b82558ca19155f0e1c5544aad922e2ab648a8aad92022ab64818aad8b422ab64168856955719bc419492f93fe24be419892e914b0b6c452c8a5155725b44fe4aa989ee19c2553c69b1101149e50a85278e8a149a552c9f7154b282c552c9fb154b1a64552c8ad111122de50588b7916e1d7a551c5e90ce52a861f68a6e8f6728443d9c8970f652a7e4c5894f8a1a253e42989ba8ddf1bbc4a74a9d94022a761a38a9d8d36282a54dc3af10e5195e0798657834607522abc7c913fd0a6632b82998532155e2ab8d7494b7282452dcd7f14b525962b4855c8f7b20fc3dec7bd10ad1ed64b187b592ca1ed63da8a9b87da0b1a423c547108f14dc423c517108f0fb4423c9bb108f05ec42d46459bc219164238de289f3138c27cc72f09f313e4322c645151d279e4fe89e78432279e10b89e780f2279a54cc9ff1533066c54cc677152f17a410c4a0d941628363e58a0d914616f23f5c6770fd7282c3f5c59b0fd718dc3f548b185560b12320ca0b0c8311d425c41058622041614481059aba04166b981059ada041608286418c8222c64f688b1941a22c254ac62704092a4e3e08a1895231764548c8330cdd2a3e4fe8a8f82122a3e1e48a8f83ea2a3e02484048c8b1cdc322c64513f92a366648a8d802a2a360078a8d8b262a364fa8a8d992e2a363068a8d8c0a2a364ff8a8d8ede2a363748a8d88722a3618f8a8d84ea2a365f88a8d98222a366148a8d8b222a365018a8d99262a363008a8d8c162a363088a8d93de2a3633e8a8d9afe2a366058a8d984a2a362c78a8d94262a366478a8d8bf62a363048a8d8c1e2a364f88a8d9a922a366af8a8d8cae2a365048a8d8be22a364db8a8d8c0e2a3643d8a8d84d22a3615a8a8d9aea10f2322c3c70c8b04943224a8b91562a2e3e584c8951319cc544ca730ced1c2644987098e061c2625f870993761c262ae870982ce150e2a18708950f1fc41674a858c6e0fba541c49f1507025c3a947cd90261f32540c5050b291fc644b87f191421a2e37d87108cd317042cd44898d16281a063c433018f0bd4063c489018d172e40088708b77066c2ddc19f0b77331c2ddc04b0b7707a42ddc6090b7709ac2ddc2690b770ad4334436594160d962e5836586ca16ee2dd87f191361f920c7ca0b031f262c0c7c8f1031f063c3f8c7f1068126c628b89b094ff120c53fc4790f911b360d386cc94fb20243c7464393fe190e66386438c8628d63038a3494f713bc1714a5394a617c2465c23b06650d064c5834191a2270218bc587062f10c44df40cb81962862133c65504cf0d04133c5571ae1098e4a5826384ce098e13183179ab20c5e6b98317820a0c5e18b88cb93da232e50688ca94f3205c26b4a77926224ba53ac43914eb15bc53ac6e914eb2d3453aca1f14eb22a45b94a6d942229b650a8a6d931e29b653683ec9453282c514ca1114531f2c514c8ab0c2915f6431857c939f331c4e7c87d139f303c4e7ca05139f27fc4e7c7db139f30a44e7c307139f27d44e7cc97139f17fc4e7c60b139f18444e7c9ef139f15bc4e7c31f139f2fc44e7cc0b139f30944e7c305139f280c4e7cc93139f17d44e7c609139f183c4e7c9f1139f35244e7cd5f139f00544e7c603139f18144e7c67d139f1f144e7cdef139f012c4e7c269139f283c4e7cd45139f28cc4e7cd5b139f09dc4e7cd77139f16344e7c299139f) (ReplayFast.packedGroup 6 0xb0634882c18d360b062d282c18a460b064fe82c18ce20b0628382c189ee0b0621f82c185820dbe10f836f83360dbe514836f82ae0dbe503836f92420dbe1b784458d8211161c1834a858327dc160ca9d05832a94160c77f05830204160ca0b058311fc160ca150583148c160c42b058321bc160c87f05831ecc160c441058319c4160c50705832824160c32b058313dc160c69d05831a44160c9ff05831384160ca8b0583281c160c15705831f4c160c7c105831114160c98f058329bc160ca6d05830b042bbc4970aef03842bbc2650aef1d2c2bbc88d0955149e0db8a7089c3282c270c917095d10fe54e843f90de10fe4fb843f88fe10fe50a843f90fe10fe505843f8f6610fe220843f8ce210fe283843f941210fe195843f89ee10fe282843f8a1210fe4fe843f8d3a10fe348843f8b0210fe0e8843f817a10fe4ff843f82ae10fe490843f89c210fe550843f931e15da0abcab702af21540abc85702af20fc0abca1902af12fc0abc55d02af02d40abc53502af12ac0abc157072110ae291842b953a10ae23f842b942a10ae040842b90fe10ae4fe842b941610ae3d9842b8efe10ae552842b887e10ae544842b8a4e10ae1d4842b8bd210ae220842b93fe10ae215862b837a18ae10f82188a4f282c293c0810a4f060c293c18107dd11064fe8441875211062f4844193fe110610f8441833611064948218887f2a7421fc523087f22dc21fca07087f282c21fc47f087f285421fc081087f21fc21fc9fd087f1ecc21fc77f087f149c21fc43f088310ac220c4410c5718ac344c1810d132284344c5bd0d130b3c344ca090d1310a4344c6fb0d132094260462b953a18ae2db862b8bb218ae28f862b93fe18ae4ce8a728b6f1c442dbc9ff0b6f087c2dbc19b152d149e2918527953a149e23f8527942a149e040852790fe149e4fe85279416149e3d985278efe149e2c0852783a2149e0e5852793fe149e0d385278bb2149e33785278e22149e45085278d4a149e360852789c2149e29285278efa149e24e8527938a149e4ea852793ae149e2ae85278836149e454885a8a47282c4734081953a0206344808086df28241b7c32b06df27f41b7c92906df087c1b7c19b06df139c1b7c25b06df0f0c1b7c0a106df02bc1b7c981043902064988081953a02065058081955602065458081940e02064978081954a02063bf8081914e02064fb808188fe020650a808181020dbe1b785238bb2148e2db85238df6148e273852383a6148e004852393fa148e0d185238e36148e296852387aa148e29185278b4a149e267814c8a47282c291ca890a471684291c50b0a4718ac291c7d115250dbe54e836f94160dbe555836f925e0dbe23f836f942a0dbe1b7852393fa148e16c85238a46149e34885278d3a149e49085278452149e55b85278a5a2ac2291c9fd0a47282c291c9f70a4719bc291c6770a471684291c50b0a4713fc291c7c10a4714b4291c3d50a472864291c6270a4718ac10243d58a76156a1b7c08106df1dfc1b7ca9d06df282c1b7caab06df2a2c1b7c92f06df229c1b7caa506df27dc1b7c47f06df28541b7c21f06df16041b7c36f07ab16941eac69b07ab096c1eac0b107ab02841eac0af07ab0f54291c2d90a47156c291c9210a4714dc291c8550a47215c291c16707210f5654e83d5914e0f5627383d582060f5607983d583360f562e883d5843e0f5650383d593ee0f5649483d5843a0f5624f83d58c720f5633883d58a0e0f564c083d587860f5627583d58e360f563b683d58f120f562ae83d58ad224ca1b7c8a706df066c1b7c21f06df28541b7ca0b06df19bc1b7c5a106df14941b7c50b06df2a5c1b7c4ff06df25d41b7c7c106df0d8c1b7c92906df14441b7c52306df1d3c1b7c52d1059020654e8081941602065558081951602065038081925e020655280818efe0206453808188fe020650a808193fe02061d480818d4202062d280818d320206040836f8bb20dbe37d836f83a60dbe442836f80120dbe4cc836f834e0dbe015836f8a4e0dbe36b836f8e360dbe4fe836f8c260dbe1c4836f91160dbe504836f917a0dbe26b836f90221e4a040ca9d010311fc040c9f701032a94040c92f01032aac040c77f010327fc040ca0b010308a4040ca8b01033544040ca0701033934040c36f010302044fe436f8a4e26aa114ca150453282c114c7c1045320fc42b4081941602064ff80818d42020634d808199fe02066638081990e020661a808180a6020600780818b2602064fa8081992e020634c808198060206142808190fa02066078081985202062c880819406020664980818c02020630580818c2202064f78081994202062fa80818c120206307808193e202066a480819abe02061d480818ce2020628380819412020644580819afe020628280819716020627b80818d3a020634880818b4a020650a80818f8a020638c80819bde020621a80818cba0206718808195720206039808180f602065b080818a7e02062b78081939e020618f80818cce02065f880818bde02066058081926602062c28081809602062be808184e202061348081841202065078081852202066a28081863202066ad80818b0602066bb808184ce020617d8081929602062c6808184ee020608280818fbe020615a808189d602061c48081878602060f48081836e)) (q (ReplayFast.packedGroup 6 0x217a11ac2351415052e0a58a7c846b27dc11ac081046b24cc11ac935046b2a7411ac8a7046b08d411ec9ff047b066c11ec5d1047b290c11ecb61047b269c11ec31f047b09d411ec76f047b082411ec2cd047b139c11eca31047b237c11ec21f047b039411ec5a5047b332411ecc87047b005411ec931047b397c11ece4d047b30d411ec8e7047b1a6411ec69b047b1a4411ec69d047b27ec11ecc03047b33fc11ec25b047b0a1411ec0f3047b040c11ecc0f047b02cc11ec0a1047b2fc411ec359047b281411ecc29047b08f4184cb8b0613086c184c49f0613302c184c59306131644184c29106130224184c42106131164184cc25061327d4184ca0306130c64184c2030613163c184cc970613324c184c583061308fc184ca1306131834184c60106130bec184cc8f06131814184c60b06130c24221c5fb08871844221c32d0887181c221c9ef0887183c221c269088727c4221ca0f08873524221c61b08871114221caaf088710fc221c1570887248422142638a9e098e4ff82638ede098e6648263990e098e2e082639112098e437826384c615de601852389960e3a289c0ef0a2727f4289ca890a271684289c1070a2716e4289c53b0a271504341450d828a300a072c0e51415098e00782638b26098e4fa8263992e098e2ff82638c16098e308826393de098e37482638872098e18f826384ea098e60782639852098e2c882639406098e64982638bea098e30482638c1e098e4f882639a92098e6af82638412098e14882638626098e6058263984a098e2c782639426098e64782638be2098e303826384d2098e50782639a8a098e6ad82639aee098e1338263802a098e30182638016098e33e82638532098e24982638bee098a24dc4f70ce91176430845d922a143222dc7370ed10396072845b93fa116e040845b91ce116e499845b927e25f2072c0e514151116081844581e6111621a844589fa111642a8445940e11166a884458f8e111650484459afe111615b879c81cb24d4072c8a701cb08d4072c9ff01cb27dc072c8df01cb0394215c9fb085722b424d40e5953a039649a80e5846a03964ff80e5914e039627380e591ce039646f80e5926203961f780e588b2039611a80e593fe039621080e58102039647380e5927e039654e80e5926a03960cd80e5914e039646f80e58cde039627b80e589fe039633b80e58ba2039610f80e59262039649980e593ee039627080e5847a03921f7c67707df27fc1f7c19b07df087c1f7c5b707df15ec10c40e593fe039608980e5876a039628880e591f2039623a80e58d0603962f480e581f2039608380e581d2039607283ef897a0fbe3a0821a8227210c089c83f02272864089c111022508f64ba823d914a156a11aca0b046b0fbc11ac98f046b24cc11ac235047b27f411ec2db047b1d1411ec917047b144c11ec83112f908d6040823591ce08d614d823587de08d634c823593f608d649a8235914e08d643782358d3a08d634882358d3608d62d28235926208d6499823593ee08d6222823588ba08d612d8235887e08d62158235940e08d62708235846a08f655b823d8db608f642b823d912e08f641f823d93ca08f61d4823d943208f63268aa8846b116c11ac459046b239c11ac29b046b0b1c11ac98f046b24c411ac933046b27dc11ac7c1046b214c11ac23d046b27cc11ac953046b254411ac55b046b0fb411ac3a9046b08d4070423d93ee08f6499823d93f608f654e823d926a08f6453823d853608f6270823d81aa08f6069823d931e08f6159823d941208f6163823d903a08f63a5823d8e1208f650c823d89ee08f6338823d8bb208f6485823d884a08f6442823d833e08f60d0823d80f608f6050823d823e08f6091823d8aea08f60f6823d847a148e43281e889c312fc270c5430ab911161f784458d3211164fd844591ce111634e84458d2211162d28445926211164fb8445888a138614084e1912e138649084e18452138655b84e18d3e138625f84e18c26138650c84e18bb22aba222c081088b0fbc222c8e7088b0b1c222c2db088b1a64222c9fb088b2a74222c935088b229c222c86f088b27dc06cc8e701b3263c06cc93101b310fc06cc4c901b320e406cc44301b3214c06cc38301b3254406cc50101b3156c06cc3a901b316a406cc53901b3036439c443f8ece10fa221c7fb099110fe34e843f8d2210fe47c843f923210fe557815688571a74215c691085727dc215c7cb08572a2c215c8f908571d9c215caaf02ad0fbe50583ef91ce29aa034c06913f50dbe5b8836f90c628b2034c06906dd09ce5b082728093012415142c18bb20b0650582c18df60b063b382c180120b0654585ce8103020422141839416060e48b818392321852040ca0b010302040c1c2c10307060c1f7c18107dd0dbe079838885832a94160ca9d05831dfc160ca0b058310ac160c5a5058311fc160ca1505830204160c925058321fc160c9fd05831ecc160c44105830b041b7c5d906df242c1b7c6fb06df1d9c1b7c4e706df06741b7c00906df2a2c1b7c9ff06df281c1b7c99906df0e241b7c71b06df06841b7c88b06df184c1b7ca0906df15741b7c76b06df135c1b7c81102f90b0654e82c1954a0b063bf82c193ee0b0623f82c1942a0b0604082c190fe0b0650582c18f660b0622082c190de0b0621582c18d3a) (ReplayFast.packedGroup 6 0x22e333808b9036022e404808b83da022e2ec808b8206022e08f808b824e022e5c5808b8a72022e06d808b81ba022e557808b89d6022e08b808b9696022e50c808b8012022e420808b840a022e6f0808b8a62022e1d4887080f32a7403cca0b00f327dc03cc69b00f324d403cca4f00f3169403cc25b00f315cc03cc69900f327ec03cc8a700f301e4045c9ff01172a74045c9f70117229c045c9350117293c045ca0b01171a6c045c5a50117096c045c699011727ec045c573011701e4045ccc7011733fc045cc87011730d4045cc0301170a14045c87d0117303c045ca050117164c045c9f50117325c045c01501173284045c5ff01170ce4045c605011735fc045ca0901170354045c0d301172d84045c69d01171a44045c8e7011737bc045ce31011724c4045c93301171f6c045c29b011730a4045c4e101171644045ca0301171e5c045cc9301171844045c9ef011704f4045c18701171e04045c667011703b4045c425011701ec045c0b30117290c045c57d01170f5c045cb8b011715bc045c209011715c4045c31f01170a44045c88501172fc4045c8db0117047c045c123011720044f54079833601e627380798b0201e64018079814201e60578079816201e620e8079843a01e603c808b811608d64c08235896e08d61628235940e08d63ba82358fa617ca076c23f01db321c076cc3501db300c076c9fb01db0a14076c87d01db303c076ca0501db164c076c9f501db325c076c01501db17fc076c33901db1814076c7db01db30a4076c59101db1e5c076c61101db27bc076ca0301db324c076c5f501db331c076c60901db183c076c9f101db3524076c61b01db229c076ca0b01db239c076cdef01db1764076c3c301db0a2c076c30901db1324076c85501db215c076c0ed046b23ec11ac81b046b205c11ac837046b174411ac53f046b2e2c11aca09046b35fc11ac36f04690c2643e8309981e0c263ed830998520c262c8830994060c2664983098bea0c2666383098c120c26307830993e20c263e083098f8e0c263e5830994320c2629f830994120c266bf8309940e0c266a883098ade0c263ef83099abe0c2618f83098cfe0c266ba830997e20c26605830980960c2613483098c8a10f2145c4f7051718d4338413d93ee04f6499813d953a04f6505813d8d3604f6527813d8b4a04f612d813d8d3204f64fd813d89c204f667f813d8d3a04f6348813d91ce04f6718813d926204f609e828b8cce0a2e714828b9c4e0a2e3c0828b92320a2e1d2828b87460a2e2e0828b87860a2e557828b81da230209ec935027b321c09ecc35027b300c09ec9fb027b0a1409ec87d027b303c09eca05027b164c09ec9f5027b325c09ec015027b328409ec5ff027b0ce409ec605027b1f6c09ecc29027b164409ec797027b184409ec9ef027b280c09ecc93027b17d409eccc7027b182409ec60f027b27c409ecd49027b186c09ecb61027b37bc09ec931027b24cc09ec9f7027b04f4145c425051701ec145c0b30517290c145c57d05170f5c145cb8b051715bc145c20905170c7c145c29105172fc4145c8db05170c64145cc250517294c321413d926204f61d4813d998e04f6650813d926a04f6643813d986a04f6601813d93f604f6142813d90fa04f6607813d940a04f62c9813d93ea04f664b813d8bfe04f63ed813d985204f62c8813d8f2e04f6308813d93de04f6501813d992604f600a813d867204f6302813d953a04f6453813d96c204f64fb813d941604f6473813d9bde04f6527813d926604f62ec813d81e604f6081813d94ee04f6557813d8a1204f6283813d8a0a04f6504813d9afe04f65c5813d827a0a2e2e8828b90060a2e521828b8afa08d61eb82358fbe08d62b78235841208d618f8235852208d65f8823591b627aa09eca09027b321c09ecc35027b0a1409ec87d027b303c09eca05027b164c09ec9f5027b325c09ec015027b17fc09ec339027b181409ec7db027b30a409ec591027b1e5c09ec611027b27bc09eca03027b324c09ec5f5027b331c09ec609027b183c09ec9f1027b352409ec61b027b27dc09ec8a7027b138409ecb61027b37bc09ece31027b282c09ec19f027b068409eca07027b354409ecd5f027b0a6409ec0ed027b1f4c09ec7c1027b14fc09ec56f027b0c7c09ecbf1027b302c09ec04b027b09a409eca0f027b351409ec28b027b356c09ec031027b0c9c09ec25f027b35dc09ec075027b0cfc11a40ed899203b642a80ed90ae03b64d480ed827a03b60768a1883431f2c0d0c4cd034313f40d0c857034315740d0c9a9034320dc0d0c8a9034108f649a823d93ee08f6072823d942a08f6505823d91ce08f6498823d914e08f637c823d8d4208f64ff823d91be08f6215823d953a08f6273823d820608f60cd823d91be08f62e8823d941608f6473823d949e08f62db823d883a08f622b823d883e08f6275823d810e07ea11ac87d046b303c11ac7db046b30a411ac591046b280c11acc93046b17d411accc7046b182411ac60f046b27c411acd43046b356c11ac53f046b138411acb61046b286411ac56f046b0c7c11acbf1046b302c11ac04b046b09a411aca0f046b34fc11acd57046b191447940e5846a03964fe80e585b60396072823d941608f64fe823d93ee08f6499823d924208f62ad823d8a2e08f6418823d9012))) (q (q (ReplayFast.packedGroup 6 0x2254040c4af0103020409ec921027b156c09ec855027b14dc1f64081953a020603c808181b602064fe808190fe020650a8081949e020625780819142020644a8081810204f6473813d824e04f64ff813d93ee04f618b813d937204f64df813d87da04f629b813d951204f62f4813d83ce04f610c813d842a04f6102813d834e04f604c813d81f212f2093c3a91511036e09e80db81b6049e4fd81278d32282a06dc07901b7282c06dc73101b712bc06dc8a101b72a7406dc08101b701e406dc9f701b704f406dc8d301b71eec06dc5a501b71a6406dc55b01b711ec06dc69f01b712bc06dc3db01b71bc406dc68f01b70a0406dc92101b70e0c06dc45101b7053406dc85501b7049406dc12701b7176406dc3c301b70fb406dc00901b714e406dc0db087b037421ec205087b07d421ec531087b066c44f442b80ee10ae080851e883b30d420ec04b083b1e1420ec76f14a90dbe6a4836f9abe0dbe14c836f8f4e0dbe333836f9a8a0dbe51c836f9ab60dbe101836f9aee0dbe14389cc827b2a7409ec13d06df282c1b7c07906df12bc1b7ca4f06df239c1b7c73106df22841b7c36f083b27fc20ec19b083b0c5c20eca97083b086420eca7315450dbe1d4836f8e220dbe539867286131b04184c9d90a490b1600a82c58c060b1630282c5986a0b1643e82c5981e0b1650282c58b260b164fa82c5992e0b162ff82c58c160b1630882c593de0b1637482c588720b1618f82c597e20b1660582c598560b162c882c594060b1664982c58bea0b1630482c58c1e0b164f882c59a920b1630d82c580a60b163f282c5984a0b1624982c58b1e0b1613982c594260b1614882c5991e0b1618c82c58be228d211ec4f112cd04f64fb813d80f204f650a813d8d4604f6277813d8dc204f6398813d953a04f6040813d91a604f63e4813d93fe04f6169813d971604f6311813d8f7604f643f813d994204f672f813d9c9a04f621a813d941604f63ce813d924a04f6243813d914204f64fd813d980604f6503813d9aa204f6029813d850a04f611a813d990e04f60cd813d85c604f608c813d847a04f667f813d96c204f2137c967040508f64c3823d93921da209ecdef027b1f1409ecc35027b01bc09ec13d047b03b411ec4ed047b204411ec9c5137908d63e48235862e08d647582358b7e2a6209eccc9027b27fc09ec76f027b1ba409ec439027b0c7c09ec275027b303c09eca05027b164c09ec9f5027b325c09ec5ff027b182c09ec611027b27bc09ecbf1027b302c09ecc2b027b164409eca03027b324c09ec5f5027b182409ec60f027b27c409ecd49027b357c09ec015027b180c09ec605027b186c09ec9b7027b2a3409ec23b01db2d2c076cb4d01db287c076c53903d901be664806f802a01be301806f8c0a01be61a806f93fe01be3b7806f8dd201be21c806f863e01be13a806f981e01be502806f8b2601be4fa806f992e01be2ff806f8c1601be308806f93de01be5f8806f981601be615806f8b2201be501806f992601be2fa806f8c1201be307806f93e201be6a4806f8c3601be6af806f853201be6f7806f80de03b64db80ed800e014a03cc08100f324cc03cca0b00f3239c03cc07901db022c4fe40e5941603963e580e5940e03966a880e58f8203963e880e580a603962a780e59c62039661a80e596c2039607580e581da039600280e5827a039603280e58cce039671380e58f02039648480e58b82039607281e1870e126a09ec5c9027b132c09ec11b027b1bac3124065990e019600780658b2601964fa8065992e01962ff80659992019630580658c2201964f7806593fe01963b780658dd2019621c8065863e019613a8065841201961488065862601966088065985201962c880659406019664980658bea019630480658c1e01964f880659a9201966af8065802a019619c8065801601966018065907601966058065867e01960328a6281db321c076c05301db003c076c59301db27d4076cc9701db17fc076ccc901db182c076c61101db27bc076c9ff01db1dbc076c6e901db10e4076c31f01db09d4076c54f01db2d84076c20901db0a44076c31301db3044076cc2901db1644076ca0301db324c076c5f501db1824076c60f01db27c4076cd4901db357c076ce3101db282c076c51701db07b4076c11b01db132c076cc0301db302c076cc2501db163c076ca1301db323c076c5f101db181c076c26901db283c076cd4501db356c076cd7701db099c076c94b01db09bc076cd6901db0784076c20501db098c076c6bf01db123c076c66701db12f4076ce2701db0324076c90901c903ae6f080eb9bc603ae41a897c81cb0f54072c52b1431022e4fb808b908e156a03cc0e500f3285403cca0b00f3020403cce5f00f3393403cc43500f3159403cc6e700f324cc03cc23d00f301e4045c97d0117156c045c80901171bc4045c855011724843614079953a01e6505807993ee01e634d8079949e01e62d2807984b601e62b980799afe01e650480798d3201e64fd8079850a01e606a807981a601e65b0807999fe01e660180798d3a01e6348807991ce01e66f780799c6201e64988079926601e661a8079994201e603c808b8502022e48b808b9242022e44b808b9156022e2ad808b8d3e022e714808b90aa022e42b808b82da022e075808b812a022e309808b8f12) (ReplayFast.packedGroup 6 0x252409ec50b027b27fc09ec21f027b120c09ec481027b285409ec677027b066c09eca99027b17a409ec421027b086c09ec9bb027b13c409ec853027b0c0c4ab4081953a020602880819422020623c8081865e02064fe8081914e0206040813d890604f64a1813d890204f650a813d827a09be046826f93fe09be10f826f928a09be505826f833609be368826f8d9e09be2db826f8cde09be33b826f884209be1c3826f8bd209be4dd826f92be09be10d826f813209be137829f8f960a7e48a829f90a60a7e503829f87960a7e202829f86062682137ca9d04df0144137ca1104df282c137c48104df2854137c47904df27dc137c50b04df11d4137c0f904df240c137c90104df2adc137c85704df0e44137c4bd04df14d4137ca1904df033434f408d953a02364ff808d843e0236028808d94220236505808d8902023650a808d88f202362de808d859e02363f2808d8f960236504808d86a60236503808d833602364a4808d84360236046826f89e209be190820d80f61fba09ec9430d4104de50a8137931e04de3fd82c681032a74040c05101032844040c8a7010327f4040c47901030cbc040ca0b01031204040ca150103120c040c9f7010304dc040c0790103020409ec98f027b0a6c09ec2c7027b1a8409ec679027b33fc09eca89027b168409ec8d9027b207409ec167027b064409eca0d027b142409ec4ff027b094c09ec4f9027b20f409ec5dd027b18a409eca07027b02fc09ec131027b138409ec07b027b214c09ec949027b23f409eca19027b0ed409ec7ab027b1f8c09ec38312d904de54e8137914e04de0288137942204de5058137890204de50a8137890604de23c813793ee04de1238137892a04de10f813791b204de4ff8137853604de16381378d4204de33c81378b4204de3ea8137903a04de0b38137832204de50681378a1204de27f813780f604de3fa81378a4a04de2de8137940e04de05f813790a604de4a4813791fa04de2708137841a22ba040ca9d01030144040ca110103229c040c47901030cbc040ca0b01031204040ca150103120c040c07901030b1c040c6a1010319e4040ca8901031684040c16701030644040ca0d010313fc040c525010316f4040ca0701033544040c9010103214c040cc87010330d4040ca9d01030144040ca11010301e4040c7db0103003c040c593010327d4040cc9701030054040cca1010317fc040c33901031814040c9fd01032524040c9f70103120c040c47901030a6c040c0ed01031204040ca150103263c040c2b3010335fc040ca0901032364040cb8b010318a4040c86f01030a14040c87d010310d4040ce4f0103397c040c79d01032d84040c4e101032acc040ca1901030c7c040c74b01032fc4040c3b501033044040c383010330a4040c40501031644040c3030103280c040c7970103007c040cc9301031844040c291010317d4040c9ef0103236c040c67d010316ec040c1d3010307d4040c2e3010315a4040c13701031f8c040cc0301031c544e7407993fa01e6508807993fe01e60cd8079951e01e61e3834a80a327dc028ca0b00a3014403cc9fb00f31a6403cc8ad1111014654e805180f201461fe805187fe014624180519416014602880818902020650a808188f202063118081810204f64aa813d931204f6455813c846b285411ac62312f904f6503813d8ae604f64be813d8d3e04f6504813d902604f6342813d8d1e04f642a813d84ca04f63e9829e81032a74040c07901031204040ca1501030144040ca0b01031bf4040ca9d010301e4040c4790103120c040c051010327f4040c7bb01031204040ca15010329fc040c9ff0103188c040c9f70103282c040c3f701030fac040c081027b169409ec69b027b096c09ec0db027b0dec09ec687027b156c09ec98b027b204c09ec37d027b066c09ec6d3027b07d409ec0dd026b152c0f640db93fa036e4ff80db89ce036e2c080db8336036e07980db8206036e05080db869609ba040ca9d010301e4040c4790103120c040c051010327f4040c7bb01031204040ca15010329fc040c9ff0103282c040c3f701030fac040c19b010307d4040c34b01030b8c040c1190103020406dc23501b70c5c06dc00701b7175406dc8e301b7209c10c40818ba202060848081806e021a028c0db00a32a74028c07900a3282c028c48100a32854028c051010323e4040c47901030d5c040c977010327f4040c47d0101014602880db80f2036e54e80db8906036e49980db88f2022a028c07900a325dc028c97b00a32a74028c93100a324cc028c93500a31204028ca1500a30fdc028c3ff00a30fac028c3fd00a311e4028c9fd00a3014406dc08101b716a406dc21f01b722bc06dc49501b727fc06dc7c30721020654e808180f2020650580818d3602062d2808193fa02062418081926a02061fb808190de02064bd808193ee02061fe808188f20206240808184b6020634f80818c2602063c480818206020627580818102036e4ff80db8336036e2c080d98142259a040c9fd0103282c040ca1501030364163405193fa014650580518b7a014635080518fa601463e5805193fe014610f805183360146273805183ea01461a5805185c601460848051826a014203cca0b00f3036c03cc9fd00f301e4040c4b5010301e4040c0db010327f4040c9f70103)) (q (ReplayFast.packedGroup 6 0x325c04ecc93013b17fc04ec5f5013b182c04ec611013b27bc04ecd47013b357c04ec299013b28ec04ec319013b0a4404ecb610411019654e806580a201965088065914e0196437806588f2019633780658a0a01965c580658906019623480659afe019650480658a1201964fb80658902019650a80658102019610380659aa20196503806594160196133806593fe019602f8065993e0196544806588b6019667f80658a9e019619780658f8a019621a80659c9e019672f80658f3a01966f78065986a0196029806584c601962d48065848e019649d8065806e01961808065880a01961c18065809e0196151806596c20196032809d828e02760e9809d834e02762f6809d93160272131c05f04c72a74131c05104c72844131c8a704c721bc131c08104c711e4131c32f04c71204131ca1504c7120c131c2e104c7098c146c28d05532a7c102428d953a0a36028828d94220a3623c828d865e0a36040828d914e0a36437828d80be0a36170828d8fa60a36240828d94160a36133828d95120a362f4828d8a360a36234828d94120a364fb828d942a0a36103828d940e0a364ff828d81de0a3607c828d820e0a3614682a9940e0aa650882a986020aa620282a9809e0aa615182a985520ae634787a284c7014c131ca9d04c70144131ca1104c71204131c47904c7120c131ca0b04c7099c131c9ff04c719bc131c50504c72e2c131c4ff04c727dc131ca1504c7081c131cd5104c7281c131cc9f04c710d4131ce4f04c7397c131c79d04c737bc131cc3504c72454131c8f104c711d4131c2b904c716ac131c25304c72d84131ccff04c50b8654e82e180a20b8650882e189020b8623c82e194160b8613382e195120b862f482e18a360b864ff82e18cde0b8623482e194120b8627f82e193ee0b8650a82e1840e0b8650382e1914e0b8628582e18b7a0b8623a82e1837e0b8655a82e185720a36190828d841a0a36278828d851a085215cca1105730c0415cc40505730e0c289428d93fe0a3654e828d80a20a36508828d89060a3623c828d89020a3650a828d927e0a364fb828d88420a364dd828d82ce0a3628b882e840f282c103c7cb040f1904103c4b9040f16f4103c187040f1704103caad040f150410342679512099e50a8267931e099e3a282678cd2099e31b880e80bf2a7402fc05100bf284402fc8a700bf020402fc47900bf0cbc02fca0b00bf120402fca1500bf120c02fc9f700bf099c02fc9ff00bf087c02fc4e700bf160402fc19b00bf176402fc0fd00bf01cc02fc07b00bf19bc02fca0900bf142402fc2b900bf064402fca0d00bf149402fc5bd00bf281c02fc90500bf1f4c02fc94900bf261402fc10900bf085c02fc32100bf017c146c3c7051b157c146c125051b0da4146c28d05910ae654e82b9914e0ae64fb82b980a20ae650882b989060ae624082b988f20ae619782b981020ae643782b984ce0ae64ff82b989ce0ae62ec82b983360ae610f82b995120ae650a82b9927e0ae61f782b988420ae64dd82b982ce0ae628b82b9840e0ae650382b992920ae64c282b982120ae647a895e840f282c103c7cb040f1904103c4b9040f1334103c5bd040f061c103c0ef040f03e4103caad040f12ac103c795040d099e50a8267927e099e163826782ce099e28b855a81030144040ca110103099c040c3df0103020415cca9d0573120c15cc4790573120415cca15057329fc15cc9ff057327f415cc7bb0573066c15cc3af05730b8415cc4eb0351099e0288267953a099e508826788f2099e2408267942a099e197826793fa099e040826794fe099e24182678f76099e13382b9862e0ae64dc82b9903a0ae61ec82b994120ae64ff82b983360ae610c82b986a60ae614f82b9940e0ae65068640853f27fc14fc19b053f284414fc949053f083410b426f93fa09be275826f9056080a133ca9d04cf0144133ca1104cf1204133ca1504cf0204133ca7f04cf27f4133c48304cf11e4133c9ff04cf1eec133c32f04cf01e4133c19b04cf0f7c133c3af04cf0b84133c4eb035327fc0d4c3170353265c54440819942020654e808180a20206508808189060206240808188f202065058081942a020604081a991f206a628581a982fe06a60c381a98fca06a60d48267826e099e6648267986a099e4fe8267850a099e43e8267830a099e3fc82679806099e6078267940a099e2c9826793ea099e2cb82678c06099e4fb8267865e099e453826788fa099e03c8267927e099e4a2826781da099e4ff82678ede099e37482678c82099e50382679292099e27682679afe099e50482678362099e69b82679aa2099e11f82678f8a099e21a82679c9e099e72f82678f3a099e6f782678da2099e337826786e6099e2d582679716099e0698267849a099e06a826784a6099e21c826796c2099e67f8267863e099e10482678c0a099e5f882678522099e33682679816099e18c82679856099e2b082678b22099e2c782679406099e50982679932099e64a82678bfe099e2fa82678c16099e30482678c22099e307826793de099e4f882679a8e099e6a182679abe099e6ad82678532099e6bb826784ce09be32d826f93da09be325826f9ae209be6b4826f9ace09be3ef826f857209be157826f878609be26e8884827b014409eca11027b2a7409ec479027b12e409eca07027b) (q (ReplayFast.packedGroup 6 0x54139c76f04e71ba4139c43904e70c7c139c27504e7303c139cc2904e71644139ca0304e7324c139c60104e70ce4139c60504e70824139c29104e70c4c139cc0b04e73094139c58f04e7284c139cc8f04e717ec139c33704e71844139c9ef04e719f4139c2a704e70cb4139c60f04e727c4139c28504e7139c139c58104e70c6c139c0f304e7040c139c07304e70ca4139ca1b0891038e45380e390de038e50a80e38f8a038e4ff80e3998e038e3ed80e3931e038e16380e38e8a038e46c80e38566038e40e80e382ce038e5c580e39412038e6bf80e3841a038e2be80e38dd2038e21c80e3863e038e13180e38522038e13980e38926038e21980e381c6099e3da88c684c7321c131c00f04c7164c131c9f504c7325c131cc0304c709d4131cc0f04c730a4131c59104c7280c131cc9304c71804131c60b04c71844131c9ef04c70054131c60d04c71814131c31304c70ab4131cc0b04c727ac11ec7df047b0ad419f42079422081e1bb8207914e081e4fe82079942081e14282079292081e103823d843e08f60cd823d89ce08f62c0823d930a08f612d823d80f208f6079823d820608f604b823d815e08f6058823d931e08f6137823d856608f64c0899e840f321c103ccff040f27fc103c98f040f0a6c103c2c7040f2364103c2b3040f2074103c167040f2e2c103ca09040f0834103c0ed040f2d844e741b1990e06c614281b189ce06c643a81b181e606c6081835880cf2844033c37700cf0204033c067036304940d8c55f03630a744b841858516055a0aeca0702bb321c0aec9ff02bb1dbc0aec6e902bb10e40aec31f02bb33240aec08102bb2d840aeca2113b9051e34089bc818f3544063ca07018f3324063c9ff018f2774063c2ad018f080c063c283047902064ff80819422020610f80c680bf2a7402fc05100bf284402fc08100bf120c02fc47900bf017c0a3c481028f28540a3c623028f27dc0a3c9b9028f204c0a3c5170ab5042660e81099836042645f810982c204261018109874204261438a60818f066c063c949021102765f4809d97ce02762fc857e811b321c046c015011b30d4046c053011b003c046c593011b27d4046cc97011b1834046c605011b1dbc046c6e9011b10e4046c31f011b09d4046c86f011b282c046c915011b23c4046c475011b2324046c493011b2fc4046c273011b3044046c291011b30a4046c319011b1644046cc0d011b280c046cc93011b1804046c60b011b1844046c9ef011b148c046cc03011b0ab4046c9eb011b0b14046c283011b0ad4046c985193d017e028805f9422017e23c805f8102017e02f808d865e02362e98065953a0196028806594220196241806588f201962408065942a019649f806593ee01964a280658a2e01964a1806594160196032808d830e023647c808d92c60236320808d8fca0236285808d89da02364a7808d826e0236503808d83660236504808d8b0e02364ff808d914e0236508808d8d9e0236417808d843e02364a4808d853e02364d9832080cb2a74032c05100cb2844032c47900cb19dc032c48300cb1204032ca1500cb24fc032c9f700cb2514032c51700cb250c032c8a700cb282c032c5e900cb0ea4032c9ff00cb0194046c50b011b16f4046c475011b06fc046cab5011b03e4046c82f011b087c046c19b011b086c046c099011b12f4046c39110ad019654e806580a201965088065941601962408065942a0196241806588f20196032808d8d56023623a82a880cb2a74032c05100cb2844032c47900cb19dc032c3a900cb1204032ca1500cb120c032c065011b04f4046c94f011b20bc046c98b011b03bc1024065953a019602880659422019650580658902019650a8065922a01960df8065811a20ba02fc05f00cb2504032ca9d00cb0144032ca1100cb11e4032c08100cb120c045405f80be019664f8065953a019602880659422019623c8065914e01964378065951201966438065802a01964fb80658902019650a80658102019622d806599fe01962a78065886a019672780658906019672f80658f3a01965058065986a01961338065840e01964ff8065999201966a880658ede019630180658c0a0196032809d8bb20276539809d8b8202763b3809d8b9202760e9809d82ba0276285809d980602760d3809d96c202763e8809d8f8202764d3809d863e027613a809d981e0276502809d8b2602764fa809d992e02762ff809d8c160276308809d93de027633e809d929e02764c5809d91920276102809d836202765f8809d92c602760d9809d9a6e0276605809d89e602766a3809d985602763a7809d8ea202766af809d8b22027614c809d94060276649809d8bea027651d809d8632027606382f880cb27dc032ca9d00cb0144032ca1100cb1204032ca1500cb0204032c45b00cb33fc032c05f00cb327c032cc8700cb0054032c47900cb120c032ca0b00cb229c032c86f00cb099c032ccc900cb180c032c60500cb27fc032c76f00cb1ba4032c20700cb3544032c54f00cb10d4032ce4f00cb397c032c79d00cb30d4032c66f00cb1414032cb8b00cb10e4032c31f00cb09d4032c065013b061c04ec185013b1f9404ec1b1013b232404ec7f9013b34dc04ecbf1013b300c04ec66d013b304404ecc0b013b281404ecc2b013b164c04ec591013b27d404eca03013b) (ReplayFast.packedGroup 6 0x181403cc06700f30ebc03cc8ef00f330a403cc59100f3280c03ccc9300f3180403cc60b00f3184403cc9ef00f301e406fc97301bf2fc406fcc0b01bf309406fc58f01bf284c06fcc8f01bf17ec06fc60901bf183c06fc9f101bf352406fc61b01bf208c06fc9f701bf153c06fc3f301bf0f7c06fc5a501bf1f1406fc43501bf393c06fce5f01bf1e7406fcdef01bf2d8406fc20901bf0a4406fc31901bf0a9c06fc9eb01bf160c06fc60701bf1f7c06fc2fb01bf09a406fca0f01bf351406fca3301bf09dc06fc58d01bf327c06fc7bb01bf066c06fc4eb01bf07ec06fc78901bf15242ae407993ee01e654e807980a201e6508807980ce01e61d8807987be01e62408079942a01e6037807994fe01e64ff8079890601e623c807993fa01e63dd8079833601e60fa80798f9a01e6266896480cf2a74033c05100cf2844033c48300cf11e4033c06f00cf0b4c033c48100cf2854033ca7f00cf282c033c05f00cf10d4033ce4f00cf397c033c79d00cf37bc033c9f700cf30d4033c06700f3281c03ccd5100f30ddc03cc07901bf037c071c00701c70f64071c9f701c72a74071c05101c72844071c48301c711e4071c48101c72854071ca7f01c70ddc071c07901c7153c071ca0b01c7017c071c69b01c733fc071ccc901c7321c071c01501c730d4071c69901c7300c071c2d301c72e2c071c9ff01c71dbc071c6e901c710e4071c31f01c709d4071cc0f01c72814071c59301c727d4071cc9701c71834071c60501c71f14071c43501c7393c071ce5f01c71e74071cdef01c72824071cd7f01c72d84071c20901c70a44071c31301c7098c071cc0b01c73074071cc1b01c722fc071cc2b01c70584071c3a101c7080c071c59101c70c5c071c9b901c70c64071c28701c7280c071c81d01c71584071c66d01c7324c071c58f01c71804071ca1301c7182c071cc8f01c71844071c5fb01c727bc071cd4701c7357c071c29901c728ec071cc9f01c71eec14f40df8a9e037e50880df940e037e1bb80df8d32037e5c580df8d36037e67f80df8b4a037e3e280df8102037e64f80df87b200ee6a8803b940e00ee5c5803b93fe00ee3b7803b8dd200ee21c803b863e00ee664803b99fe00ee601803b941200ee6bf803b96c200ee104803b852200ee131803b983a00ee60d803b91de00ee31f803b82be00ee081803b919200ee0a6803b83a600ee01d80df8066037e0fe80df84b6037e06985ca80f327f403cc7bb00f1019e54e806780a2019e50880679416019e02f80678d36019e67f80678902019e50a806780de019e53f8067986a019e34c80678906019e23c806785a6019e5c580678c46019e34e80678d22019e2d280679cbe019e7278067886a019e3e280678f3a019e6f7806793ee019e3e58067900a019e3e68067899a019e55b806781da019e5b0806780ce037e4fe80df8a2e1572033c86f00cf27fc033c76f00cf3324033cc0300cf019c06fcd4f036101be505806f80de037e3e380df902e2152040ca110103281c040c3770103020406fc15d01bf08fc029406f96c201be61a806f953a01be028806f942201be241806f890201be23c806f941601be21a806f9c9e01be72f806f8f3a01be02f806f8b4a01be34d806f8d3201be601806f922201be503806f9aa201be4fb806f942a01be103806f8a9e01be6f7806f99fe01be071806f842201be1bb806f914e01be437806f813201be0bf806f800e01be0ca806f928201be03780df9716037e40d80df8a0a037e2ca80df8952037e06f878e80df269c037c31f00df1dbc037c20900df35fc037ca0900df3324037c86f00df321c037cc0300df1694037c7c500df37bc037cc3500df0a44037c26300df3074037cc1b00df22fc037c64f00df0584037c20300df0e84037c4a700df1e24037c12500df327c03740998a9e02664d38099863e02663b78099841202666bf809994120266664809994220266503809986ee02666a88099914e026643780998d36026667f80998d22026634c80998b4a02663e28099986a02660b48099847a026613180998522026617c80999716026624980998866026617a80998526026640d80998a0a02662ca80998922026624680998b0e02664c580998ce2026625380998132099e10282678f12099e49c8267847e099e4b182678bfa099e32382678102099e1e182678c92099e0b282678d92099e10a826785d6099e2d484f2847b169411ecc1d047b23bc11ec64f047b040c11ec939094d05a6453816982d208f6177823d8dde0bc2108c8a7042321bc108ccff04232854108c7db0423263c108c2c704231d14108c8d904230acc108c81d0423059c108cb8b04232824108cd7f04230834108cb610423084411ec493047b10cc11ec2f5047b12441334211990e084600782118b2608464fa8211992e084600a82118ede084637482118872084618f821184ea08466078211985208462c882119406084664982118c02084619c82118c0a084610482118522084618982119816084661282118b1e08465098211991e08462fd8211866e0846308821193de084633e8211854e084619682118c1e08464f882119a9208466af8211853208463e282119bde0846108823d84e608f664f823d947608f63c2823d84d208f6507823d847a1182139cc8704e7003c139c59304e727d4139cc9704e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a74009c483002711e4009c48100272854009c067002724fc009c01300df25144be4013953a004e02880139422004e505801380be004e34c801393ee004e241801388f2004e2408013942a004e0338013927e004e4a28013931e004e15980139afe004e504801391b2004e5c58013858e004e3bd8013940e004e1bb8013914e004e34d801399fe004e2d28013886a004e72780139cbe004e3ce801393fa004e65080139292004e009806f953a01be4fe806f843e01be028806f942201be240806f942a01be23c806f890601be033806f931e01be159806f941201be163806f903a01be3bd806f940e01be4a1806f928a01be505806f80be01be34c806f8b4a01be4fb806f833601be080806f841a01be145806f93fa01be34e806f8d2201be50a806f8ab601be0ab806f887e01be2b4806f8f6204da009cc3500271f6c009c0ed00272d84009c81d0027331c009cd510027003c009c593002727d4009cc03002715bc009c31f002709d4009cc0f002730a4009c5910027280c009cc99002717fc009c28500272fc4009cc0b00273094009c58f0027284c009cc95002717d4009c33700271844009c9ef00271824009c60f002727c4009cd490027357c009c59700270ce4009c605002719f4009ca0700271f14009cdef00270404009c20d002715f4009c01f00270a44009c3190027160c009c2fb00273244009c5f10027181c009c2690027283c009cd45002728cc009c461002709dc009c2b500270bf4009c1e9002710cc009c2f5002701cc009c19f0027004c037c1d700df040c15b4069851601a62708a1880cf017c033c06700d31764034c05100d32844034ca0b00d31a64034c5a500d327dc034c9390d3d019e5b0806780a2019e5088067953a019e02f80678b4a019e50580678d32019e03c8067940e019e0808067986a019e4fb80678906019e23c80679bde019e21a80679c9e019e24080679cbe019e3ce8067942a019e3e280678d36019e037806794fe019e16980679716019e0338069876201a61d7806981be01a609280698a9e01a66a8806999fe01a66648069990e01a600a8069980601a64ff80698ede01a63748069887201a618f806984ea01a66078069940a01a62c9806993ea01a664b80698c1a01a63028069841201a603480c78522031e64f80c78626031e2ff80c79816031e30580c79856031e30880c78b22031e4f780c79406031e33e80c79926031e2fa80c78c12031e30780c793e2031e6a480c79abe031e14c80c78212031e07180c7810a031e5f480c797ce031e08e80c68203040449b40c7953a031e02880c79422031e24180c7902e031e50580c78f8e031e50380c79bde031e34d80c799fe031e24080c7942a031e3e280c7986a031e6a880c79992031e34c80c7990e031e21a80c79c9e031e72f80c78f3a031e5c580c793fe031e3b780c78dd2031e21c80c7863e031e15680c78506031e1d780c78762031e2d280c788f2031e4fb80c78a0e031e3bc80c7894e031e34680c79272031e0e180c78372031e3f680c7848e031a042ccc9010b300c042c9ff010b1dbc042c6e9010b10e4042c31f010b09d4042cc0f010b2814042c593010b27d4042cc97010b0824042c291010b0c4c042cc0b010b30ac042c591010b280c042cc93010b1804042c60b010b1844042c9ef010b17d4042c609010b183c042c9f1010b3524042cd5f010b0054042c60d010b1814042ca09010b35fc531406993ee01a661a8069953a01a60288069942201a6241806988f201a66f78069886a01a67278069890201a672f80698f3a01a650a80698f8a01a602f80698b4a01a650580698d3201a634d806980de01a653f806985a601a65c5806980ce01a61d88069875e01a603c806981be01a62a78069940e01a61f9806987ea01a61ef806993fe01a667f8069850a01a63dd8069885601a60cd806980d20216071808584b6021660e80859836021645f808581a6021606a80858c9e02160b1808582be0216101808589d6021618b808587b2021613d808583f6021610b808594120216042815d85420576168899a824b153c092ccff024b27fc092c973024b23bc092cb6101c73544071ccc901c7321c071cc0301c727fc071c76f01c71ba4071c43901c70c7c071c27501c7303c071ca0501c7164c071c9f501c7325c071cc2901c71644071ca0301c7324c071c60101c7182c071c61101c727bc071cbf101c7302c071cc2501c7163c071ca1301c7323c071c5fb01c71824071c60f01c727c4071cd4901c7357c071c01501c71834071c60501c719f4071ca0701c70824071c9b701c70a44071cc9f01c71eec071c19b01c701a406340df940e037e4ff80df8ede037e37480df8872037e18f80df990e037e67f80df93fa037e3dd80df8336037e03480df84de037e5b080df917e037e4b380df818e037e04b80df8522037e43d820880f301bc03cca0b00f316d403cca9d00f3014403cca1100f3120c03cc06f00f30f6403ccd7f00f3282403cca9d00f3014403cca1100f3282c03cc05f00f31a6c03cccff00f3120403cca1500f301bc03cca7f00f3332403ccc8700f3005403ccc3500f31a6403ccc0300f3120c03cc47900f30b4c03ccb8b00f327fc03cc76f00f31ba403cc43900f30c7c03cc27500f3303c03cca0500f3164c03cc9f500f3325c03cc60d00f3) (ReplayFast.packedGroup 6 0x8c02fc45b00bf33fc02fcc8700bf30d402fcc0100bf153402fc87d00bf303c02fca0500bf164c02fc9f500bf325c02fc01500bf017c033ccc900cf1834033c60500cf27fc033c47900cf19bc033c54f00cf20a4033cd5100cf1f14033c43500cf393c033ce5f00cf1e74033cdef00cf2d84033c9a700cf0c7c033cbf100cf302c033cc2b00cf1644033ca0300cf324c033c60100cf182c033c61100cf27bc033c67d00cf019c03ccc9f00f317d403cc60900f3183c03cc9f100f3352403ccd5f00f316b403cc50500f3064403cc89b00f32e2c03cc053136d019e4fd80678996019e30e80678dda046a02fca9d00bf014402fca1100bf11e402fc02300bf120402fca1500bf120c02fc2c700bf059c0454023953a008e02880239422008e50580238026008e4fd80238d32008e23c80238cde008e28480238cee008e4fe8023914e008e41480239aa2008e50380239802008e21a80239c9e008e24080238906008e72f80238f3a008e50a802393ee008e61a802396c2008e02f802389ce008e10f80238336008e0e8802380ee008e28280238996008e23480239716008e504802380ce008e051802380f2008e12680239276008e4a480238e3e008e140802386e2008e30f80238046031e4b380c782ca031e05580c78432031e03880c780fe0a5203cc8a700f327f403cc19b00f3074403cc21f00f324fc03cc25b00f301e4063c0a1018f03b4063c49f018f059c063c4211375028e50880a393f6028e41480a3940e028e50580a38d32028e12980a39276028e44480a38502252203ccca100f327f403ccc8700f333fc03cc25b00f3034c03cc0d500f3028403cc06f00f3259c03cc21b00f32fa403ccbe700f3035c03cc63f00f3001c16a40678996019e50580678d32019e337806789fe019e33b8067927e019e16380678b36019e3f580678c52019e0b380678b62019e0ca80678f82019e255806780d2019e2ae8067892e1e0a02fc93f00bf328402fc9fd00bf321c02fca0b00bf1a6402fcc3500bf27fc02fccc700bf1f6c02fc98f00bf0b1c02fc7eb00bf003c02fc8d900bf0acc02fc81d00bf059c02fc00700bf164c02fcb8b00bf282402fcd7f00bf083402fc0ed00bf29d402fc9f500bf15f402fc31f00bf325c02fc20900bf09d402fc5ff00bf0a4402fcc0f00bf182c02fc31300bf236c02fcc2900bf012c02fc59100bf280c02fcc9300bf28ac02fc60900bf09b402fc26b00bf27bc02fc9f100bf017c033c69719fd017e650805f802a017e663805f8c06017e4ff805f8fb6017e007805f8b26017e4fa805f992e017e2ff805f8c16017e005805f8cfa017e4fe805f8f8a017e6f7805f939e017e134805f81ae017e507805f8fbe1182009ca9d00270144009ca110027120c009c01300bf11e402fc9b900bf204c02fcb6100bf022c02fca9d00bf014402fca1100bf282c02fc05f00cf1a6c033ccff00cf1204033ca1500cf004c033ca7f00cf3324033cc3500cf1a64033cc0300cf120c033c47900cf0b4c033cb8b00cf27fc033c76f00cf1ba4033c43900cf0c7c033c27500cf303c033ca0500cf164c033c9f500cf165c033c9f700cf019c03cc93f00f326e403cc81300f303b403cc20900f30a4403cc31300f3302c03ccc2b00f3164403cca0300f3326403cc60d00f3181403cc3d900f335fc03cca0900f326fc03cc98b00f3207403cc31700f3169403cc43500f3393c03cce5f00f31e7403cc9fd00f3328403cc28500f31eec03cc19b00f317fc03cc31900f3096c03cc49f00f3086403cc60b00f3158403cc0d300f3035403cc0a300f3024403cc61100f3163c03cc9ef00f3284c03ccc9500f317d403cc60900f3183c03cc9f100f3352403cc61b00f301e4063ca07018f0ddc063c981018f0a7c063c3af018f071c31d4079994201e64fe8079980601e63e28079941601e66f780798f9601e642b8079939601e636d8079850201e644c8079914601e60298079840a01e62c18079842601e617d8079992201e62f880798c0e01e61348079941e01e623080799ad201e66b380798fbe01e6157807984de01e626e80798206054a009c06700271b44009c01300f3019c03cca9d00f3014403cca1100f3120c03cc94500f311e4045406f999201be4ff806f934e01be18f806f84ea01be607806f940a01be2c9806f93ea01be2cb806f8c0601be302806f9aa201be5f8806f981601be615806f8b2201be501806f993201be2ff806f8c1601be308806f93de01be33e806f992601be2fa806f8c1201be307806f93e201be6a4806f9abe01be14c806f8ede01be104806f940e01be3e2806f9bde01be148806f936e01be18c806f983a01be13e8c1a8027017c009c5a500272a74009c05100272844009ca0b00271dec009ca0700271a74009c69100271a64009c48100272854009c47900270404009c01300df2824037c7c700df205c037c50700df1d8c037c50300df2164037c67100df210c037c83f0195004e02880139422004e3bd8013940e004e009806f93fa01be033806f914e01be1bb806f929201be4a2806f80a201be508806f953a01be02f806f8b4a01be505806f8d3201be4ff806f93fa01be0cd806f843e01be240806f942a01be4fb806f8d3e01be524806f927201be106806f81e601be081806f89e201be4b3826e80270144009ca110027)) (q (ReplayFast.packedGroup 6 0x1464fb8051886a014650880519c9a014602a8051942a01462b28051866a014623f8051949e014650580519c62014672f80519bde014634d80518d22014634e80519266014637380518536014667f805184b6014652180518afa0146308805181a6014606a8051816601462b980518ade0146104805193de014627080519716014618f8051852201465f8805191b6014618c8051984a01462c18051860a014617f80519406014650980519926014664780518bea01462f880518c12014630380518c1e0146134805193e2014650780519a92014630d805180a20196503806589fa01962688065834201964d48065818a1b5a02ac9fb00ab004c02ac0fb00ab229c02ac9fd00ab139c02accc700ab328402acc8700ab300c02ac28500ab21f402acc0f00ab281402ac9ff00ab1f6c02acc2900ab0c1c02ac9f500ab325c02ac5ff00ab182c02ac02300ab282c02ac69b00ab33fc02ac61100ab27bc02ac69d00ab1a4402ac7c500ab284402ac9f700ab198c02ac66500ab194c02ac5a500ab005402ac60300ab002c02ac10b00ab072c02ac07b00ab148402ac1a700ab2d8402ac05500cb397c032c2c700cb24fc032c98f00cb24cc032c8ed00cb2074032c81700cb206c032c6d700cb290c032c57d00cb1d2c032ca0900cb35fc032cb8b00cb15bc032c20900cb015c032c31f00cb0a44032cbf100cb236c032c31900cb1384032cc2500cb160c032c30500cb0bfc032ca0300cb284c032cc9300cb323c032c5f500cb17c4032c60900cb181c032c60f00cb09a4032c9f100cb283c032cd4900cb186c032c06500f3278c03cc9e500f32a2c03cc85700f3281c03cc7c100f3221403cca1900f30e5c03cc0c500f31c8426040659bde01967268065886a01963ce806588c201966b48065819201961148a1880ab27ec02ac01300ab03ec02ac8a700ab27f402ac4e700ab27fc02ac02300ab282c02ac69d00ab1a4402aca1100ab27dc02ac65300ab148402ac1a700ab263c02ac93300ab23b402ac9b500ab1b5c02ac74b00ab1e3c02ac79100ab15d402ac88d1179008e4fe8023804601561a38055942a01564538055802601564fd805581f601560e5805580f601562908055803601560c6805588f201562408055949e015650580559422015602f8055940e0156442805583c601562b98029942a00a60098029941200a602b8029872e00a60bc802986aa00a62758029805201564c08055811201562378055903a015602a885a80bf282c02fc7cb0ebd0146504805193f601464428051823e01460918051872e0146533805186aa1ea2011c9fb0047004c011c0fb0047229c011c9fd0047139c011c9ff0047008c028ca0100a31cbc17340238026008e453802393f6008e4fe80238216008e2908023834e008e07d802389ce008e4ff802393ee008e0c6802388f2008e0118051890601461638051941601460b380519012014640b8051865e0146504805180ae0146520805182f2014631c80518ec20146476805189fe014627b80518e9601463a4805189c201465498156804727f4011c4790047004c011c9fb0047229c011c10b00471484011c1a7004703ec011c4e700472844011c931004724cc011c9ff004727dc011ca0b00470d5c011c5a300470ea4011c74b00471d24011c67b004713fc011c4f70047055c011c7c100472864011c14b09c1004e54e801393ee004e02880139422004e24180138902004e23c8013942a004e50580138026008e4fd80238d32008e011805f80be01962e38065937e019636980659316019607f84ca80bf27dc02fca9d00bf014402fca1100bf120c02fc47900bf120402fca1500bf282c02fc01300bf27ec02fc69900bf008c02fc05f00cb063c032c36500cb1fa4265405f8026017e4fd805f8b92017e54e805f80a2017e508805f8902017e50a805f8046017e53f805f93fe017e4fe805f8336017e23c805f8906017e3dd805f9416017e009805f80be01961ef8065875e0192033ca0b00cf1f1c033c817028d01964ff806593f6019634c80658cee019618b8065937e019610c8065931601960b280658c6601963fc812e80bf2a7402fc05100bf284402fc48100bf285402fc02300bf29fc02fc9ff00bf27f402fc19b00bf174402fca9d00bf014402fca1100bf11e402fc48300bf008c02fc9fd00bf1eec02fc48100bf285402fca7f00bf004c02fc9fb00bf20a402fca0700bf282c02fc69900bf0c5c02fc1a900bf086402fc21700bf07dc4a440238026008e4fd80238b92008e4538023953a008e02880239422008e50580238026008e4fd80238d32008e2408023942a008e23c80238046017e4a1805f80be01964fe806580ca019e14080678ace14ba02fca9d00bf014402fca1100bf11e402fc01300bf27ec02fc48100bf285402fc48300bf282c02fc69900bf1fac02fc9ff00bf20a402fca0700bf066c02fc21f00bf017c033c18700cf0d4c033c0ef00cf2a64033c21b00cf1884033c42100cf0a04033c2b300cf26ec033c94900cf2824033c81d00cf0834278405f953a017e028805f9422017e23c805f8026017e4fd805f8902017e50a805f9416017e34c805f8fd6017e3f2805f88ea017e140805f913604f2011c9f700472a74011c05100472844011c48300471204011ca150047282c011c013004727ec011c6990047) (ReplayFast.packedGroup 6 0x8362fa820d8c120836513820d9a9208366af820d802a0836306820d8c0a083630d820d9bde08361c28a5081d73324075c19701d730a4075c18901d7325c075c5ff01d7182c075c02901d705fc075cc9301d717d4075c60901d7289c075cd4901d727fc075c76f01d71ba4075c54f01d72d84075c20901d705e4075cbf101d7302c075cc2501d7288c075cc8f01d717c4075c60701d7286c075cd4501d73584075c01501d71834075c60501d7186c075c0eb136d081e1118207846607f2012c9ff004b0f2401241fd942a07f64fe81fd92aa07f649981fd859a07f603286cc804b0f1c012c4f1004b259c012c025043507ee4ff81fb801607ee0cd81fb82ae085a0fbc7d310a907ce4fb81f389961a7a0f8c77713ed075e1e78202831f229c0c7c281031f25ec2044189940a063a007c00f031106c65028188835309d460841a184ea303a0cbc87d181d06561488312831f0c1c4fa41898b2627d20c0c305140505fe2c88a0282f30c5418f41758d3205d62d2815482d305d450a416789c227da0b1c80313f9057e24083b281930324505415d87aa27da0adca8b141505664a48a1082af28fc508414b943a28420a3c619140104f628285aa826f0e54483412f903e2802092c1811279048e2658938823f0c9c106411d8b4a184a085c40714210426453842c81932284064c8e10b79002e505800b8192002e34d800b80160d1a080c0fb020301ec080c3b10395038e07d80e393fe038e0ac80e38336038e27380e38432038e17180e3875e038e0ad870a818f1cbc173400b93ee002e00580c78192031e07180c787c6031e08080c78902031e50a80c78c46031e12880c78026031e063810993fa042634f8109899604264fd810981f6042607b897c818f002c063c0e3018f0f8c063c101018f1204063ca15018f2894063ca09018f1ddc063410180160406009810181ae282a071c00b01c7004c071c48301c7282c06bca1101af166406bc9fb01af12bc06bc0fb01af0c3c06bc68f0d3d032600980c98016032650080c98192035e50a80d78902035e50580d78b32035e4fd80d781f6035a00bca09002f015c00bc9fb002f03ec00bc8ab002f037c00bca07002f098400bc39d002f12ec00bc4b7002f05e400bc2d1002f005c0c440df9412037e4fd80df8502037e45580df82a6037e50380df872e037e06284ea8193032406fc9f701bf1a7c26540cb878e07c2064c0c90197032c06fca0101bf038c06f40ff834e1aba071c00b01c7188c071c9fb01c7004c071c18d01c703ec071c0e301ff27f407fc97d01ef204c07bc69f01ef215407bc68f0f41038e00580e3818e038e50480e3902e26e206fca0101bf27ec06fc01301bf03ec06fc00b01af004c06bc9fb01af063406bc69f01af233c25740cb9402032e4fd80cb8026032e07d80cb8016032e24180cb9422032e50580cb895e032e18780cb8d1e1a7a064c8e71415031e00980c793f6031e0c680c78906031e50580c791ce031e07d80c78016031e2f380c7818e03261f980c9875e032652080c99322032642e80c98f920f82063c00b018f139c2ab40c59412031602b80c59302217205bc281016f0cbc2e140b5895602d625380b5816e02d650a80b582ae02d605a80c5923203164218500816b12ac05ac4a7016b02dc05ac55d016b055c05ac0b51525028e1c8871281171a0c2884079820a01e613885848017002c4fb4065942a019629b80658a2e01961c8838c80ab15a40f9400b80160156265869e80a319544a540298c2227ba011c68f0ab9002e005802388ce282a00dc69b08b5002e009800b93f6002e07d800b8016006e00d8023831a008e4fb802392721a7a00dc9f70037284400dc01b00472854011c47f0047234c011c9330047211c2ad401b93ee006e009801b85b6006e140801b85ee1a7a005c0130017002c00dc66100370d1c00dc0130037229c00dc9fb003727f400dc00b0037170400dc1970037198400dc66b0037196400dc0fb0037072c00dc07b0037148400dc01b0047139c011c9ff00470634011c0230053120c014c48100532854014ca0b00531904014c7e50053263c014c32500530cbc014c2c700531d9c014ca07005325ec014c2b3005317ac014c15300532074014c50b00532524014ca090053034c014c0d5005302bc014c11f0053048c014c7d3005307a4014ca411161008e009802393f6008e0c680238016008e33080238cd6008e453802381f6008e4fe80238396008e03d80238a42008e00d80239422008e0118029942a00a65278029941600a602f8029940e00a6442802983c600a62b9802880472844011c013004727ec011c18d0047229c011c9fd0047002c011c01300471984011c66b004727ec011ca0b0047017c011c357004715cc011ca0700470b04011ca0900470e74439400b8046002e00580519402014634d8a0a8017004c005c02300171694005c9fb001703ec005c9f70017002c028c9390d3d002e009800b8046002e331800b8cca002e329800b8b4a002e650800b990e002e00a800b93f6002e07d800b914e002e4fe800b89ce002e663800b8c06002e601800b850a002e43e800b981e002e502800b93fe002e3ed800b9852002e183800b93ea002e64b800b8bfe002e305800b8016014608580518396014603d80518a42014600d8051834e014607b805196c2))) (q (q (ReplayFast.packedGroup 6 0xd040d8c685030308140c0c6fb030312740c0c1e1030319d40c0c6271175030650080c193fe030613380c18016030616b80c184aa03060c980c186a2030664f80c1942a03063e280c1846e03065c580c196c203064fb80c1941602467278091940202464ff80918442024650a8091986a02462a7809191ce024667f80919806024672f8091801602460338091847a0246042809197d202465f38091800e02461d780918f5e02461268408810b37bc042c00b010b0d0c042c79d010b30d4042cc03010b321c042cd51010901e61338079940201e61348079850201e603c809181f602460c68091829a0246347869e80f3030403cc9ff00f3099c03cc9f700f3153c03cc65700f3282c03cc8e700f333fc03cc26900f3300c03cc28100f31dbc03cc6e900f3332403cce5f00f3002c03cc34300f3321c03cc01500f330d403ccb6100f337bc03cc20900f305e403cc1a100f306c403ccc9700f3183403cc60500f3024403cc8a700f3063c03cc19100f325ec03cc1d100f3160403cc1cb00f3393c03cc1a500f3327c03cca7900f3040c03cc5ff00f335fc03cc8ef00f325cc03cc60b00f330a403ccbf100f300a403cc17f00f3302c03ccc9300f3309403cc5f500f3288c03cc60900f3323c03cca2700f317c403ccd4900f3181c03cc61b00f3286c03ccd4500f3358403cc18100f30ef403cc7a700f338c403cc20300f31f7c03ccd7500f3014403cc7cf00f32e2c03cca4700f3160c03cc2fb00f3163403cc27700f30c4403cc28900f3357403cc33b00f3199c03cc6e700f31b8c03cc56500f3398c03cc7c500f1060667f818199920606643818193fe06063b781818dd206062a7818196c20606104818182f20606133818192e606065f881819816060661281819446060664781818be206063038181943606060d081818362060664b81818bfe060630581818052060600a81818c1a06063028181985206060bf8181992606062fa81818c12060651381819a92060630d818194160606005818194f206067278181808e06066f781819cbe06061a18181942a06063e281818f3a060652d818183d206061868181847606066a78180812327dc048ca0b0123239c048c09104532284114c89704531a7c114c4bf0453131c114c4270453156c114c15d045314dc114c3ed04532704114c85b04531e44114c17b0453145c114c68504531274114c4a1045319d4114c1e10453079c114ca95143102465008091818202464fb8091941602464738091812208a6114826b93fe09ae111826b8d3e09ae266826b940e09ae2ad826b82ba09ae08f826b8a8e09ae29b826b87da09ae4e0826b90b609ae3c8826b8b0e09ae0bd826b936609ae4be826b866609ae342826b909209ae24e826b894209ae425826b8cea09ae363826b83ce0bca114ca0b0453239c0ffc62303ff25f40ffc81303ff27040ffc9d310b502467278091940202461348091846e02465c58091812207fe06981ff81aa07fe61a81ff818207fe4fb81ff980607fe14081ff9cbe07fe00581ff868607fe50a81ff83fe08a63ce806e810b021411e406f941601be473806f8c4601be5b0806f8a9e01be67f806f990e01be34f806f899a01be503806f92fa01be08f806f902601be342806f938201be1a0806f8efa01be2c3806f919201be0fd806f993e01ba0ffca0103ff27fc0ffc21f03ff327c0ffc09103ff09040ffca1503ff1f140ffce4f03ff09a40ffc23703ff2e2c0ffcb6103ff034c0ffc0d503ff30d40ffc26703ff27dc0ffc54f03ff282c0ffc8e703ff397c0ffc06703ff1a7c0dac00b036b0d0c0dac79d036b37bc0daccff036b300c0dacc87036b13340dac123036b35440dac23d036b040c042ca6501090246060809193fe02461338091940202464fb809194160246473809184d202461408091801602461a8809184aa0246231809185ae02460c580918326024611980918442024607a809192f6024611b80918d3e02460ae8091898e024207ac00b01eb27fc07aca0b01eb239c07ac0f5036b229c0dac047036b072c0dac13d036b176433740f584ce03d650080f5801603d64ff80f588c603d61a180f59cbe03d612a80f59c9e03d63ce80f585ae03d611080f5942a03d60c980f586a203d664f80f5986a03d64fb80f58a9e03d667f80f5980603d664380f5846e03d65c580f583fe03d609980f597ce03d65b080f58d3e03d6266806e81832824060ca791415024614080919142024644b809192f202464558091940e024607a809194120246060809183fe024604881b5845206d60a081b5860206d613c82a281eb285407ac7c701eb13b407ac4c301eb240c07ac1b501eb03d4135c54104d713ec45d426984ce09a630b869e83ff07540ffc1ff0181099e4fd81f084c710844e04251843e276a126c223049b08cc126c7e1049b203450a423d801608f61a1823d990e08f650a823d80de1e72114c097045307fc114c4f104530ec44c140d993fe03660cd80d98016036610f80d981b222e210dc9fd0437284410dc3c90437147420142138266084e4fe8213804a0b8a108c4e509950836418897c831307cc4fd4181999206060cb8181985206060c48181992e06062ff81818c160606014818193fe06063b781818dd206065b08181841206060bc818197e206066058181984a06060c0820d9926) (ReplayFast.packedGroup 6 0x11c012ce4f004b282c012c03b004b29e4012cd7f004b2824012ccff004b2804012c54f004b27fc012c193004b176c012c525004b1f2c012c7c1004b281c012c11f004b37bc012c0f5004b01cc012c1f1004b1a7c012c55b004b0574012c30d004b300c012c68f004b151c012c537004b0014012c06f004b07b4012c85b004b2504012c025011b139c046c1d3011b0544046c1a7011b05ac046c2d7011b0454046c0b3011b2e2c0464115800a04564ff8115883e0456199811593c20456424811588e60456379811591ee04563ad8115822a1aba046ca0b011b1f2c046cd51011b281c046c9ff011b099c046ccc9011b397c046c00b011b0d0c046ca15011b1e74046c7c5011b23e4046c767011905ae1c1816b846605ae12686ae804b30d4012ccff004b2804012c9ff004b397c012c00b004b040c012c7cf004b06dc012c973004b2e2c012c16b004b0b5c012c02502ef085c0bbc0d302ef327c0bbc41f047905ae61a816b99fe05ae500816b93fe05ae10f816b844605ae110816b993e08f207ac9ff01eb002c07ac26701eb0cbc07ac04701eb282c07ac03b01eb280407ac5db01eb1f2c07aca0701eb047c07ac4f101eb064c07ac40901eb393c07acc3501eb33fc07ace5f01eb072c07ac58101eb074407ac5d901eb051407ac13301eb1f3c07acc9f01eb069407acc0301eb03d40b5cbe702d72e2c0b5c30d02d70c840b5c0d302d709040b5c0bd02d708f40b5c50902d70ef40b5c41f02d719d40b5c8d5078503fe42a80ff902625f2048c80912f901be404806f902625f201dc03b00df282c037c69b00df27fc037c03b00df1694037c00b00df282c037c92100df2804037c25900df088c037c06f01232154048c81312f90216287808582ee25f201dc9f700770a0401dc03b010b1a7c042c2f7068d00ee140803b810a00ee453803b807602464ff80919416024647380918ed2024654480918466024639980918e6a024604880ff80f603fe29680ff8d3e03fe2ad80ff898e03fe2a380ff8a6e03fe1f680ff937603fe2c380ff818203fe44b80ff926603fe2d080ff943203fe2f080ff8f822182060c9ff0183002c060c047018313c4060c7910183296410a4091941602464738091810a02464538091839602462ec80918cde0246284809193fe0246505809180760246133809191ce02460428091914e02460e580918f9e024607e80919412024604880c19422030649980c1908e156a048c8a701230744048c1a50123006c048ca150123002c048c18f012325ec048c3bf01230c84048c0bd0123025c048c4f101230c34048c23b0123281c048c97d0123202427e40859416021604f808590120216409897c81030efc28a4079941601e604f8079901201e6409897c80cf0bdc34f403b941600ee01d80679422019e4fb806780ce01e6499807991ce01e6423855a80df2024037ca1500df20c4037c98d08b9019e508806793fe019e50580679402019e47380678016019e43f8067912a019e2f28067942a019e11180678ab6019e29b806787da019e4e0806790b6019e2c3806782d6019e09480679366232a01dca0100770a0401dc9f7007700ec033c2f70d3d00ee03c803b93ee00ee039803b80f600ee133803b940200ee134803b850200ee505803b93fe00ee005803b80ce00ee453803b831e00ee0c8803b92f600ee023803b8e7e00ee34f803b8ab600ee16e803b89e200ee0f4803b8d1e00ee2a3803b8a6e00ee503803b87da00ee42d803b83ee00ee53c803b941200ee190803b807601be231806f844601be1de806f883e01be199806f81aa01be069806f815e01be12c806f893e01be51e806f842a01be18e806f831601be0db806f930201be155806f82a201be101806f801a01be13082a48077002c01dc2670077229c01dc047007701cc01dca0900770c8401dca01007737bc01dc07b007707a401dce4f007730d401dc9f70077153c01dcb61007727fc01dca0b0077239c01dccff0077300c01dce5f00770d0c01dca1500771e7401dc7c5007701bc01dc0d50077034c01dc0af007702cc01dcb8b0077020401dcc9f007700ec042c23d010b0214048c18b01232fa4048cbe70123136c048c12b055501be453806f940201be005806f86a201be16b806f827a01be119806f849a01be337806f8bb201be0e9806f81fe0542033c06700df2804037c9f700df282c037c8e700df01bc048ca79012309ac504406f941601be47381fe80cf27dc033ca0b00cf239c033ca1500cf188c033c69f00cf12fc033c4c700cf019c037c8a100df225c037c97900df0574037c97d00df204c037c9c100df0d04037c68500df216c037c9d10301019e06080679402019e069806781aa019e4fb80679416019e4738067942a019e1348067846e019e5c58067986a019e60180678502019e72f80678016019e1a180679c9e019e048806780ce01be3ce806f80de2822048ca0101230304048c0d5012327dc048c9ff0123282c048c26701232854048c69f01231334048c7c5012309a4048c23701232e2c048cb6101230a04048c21f0123327c04841b194f22822060c9f7018327fc060ca0b0183239c060ca1501831a7c060c4c7018312fc060c4cd018309a4060c2810183002c060c2d7018308cc060c0c1036322840d8c897036325e40d8c235036305740d8c8130363)) (q (ReplayFast.packedGroup 6 0x1e72006ca07001b0ac4006c2ab001b080c006c00d00cf2a6c033c26100cf0aec152403b899a1a7a012ca0b004b239c012c9f7004b282c012c03b004b1a6c012c9ff004b282c012c267004b0094033c9fd00cf00ec033c067010b01e4042ca11010b156c042c07b010b066c042c251010b0214046c8c1011b13bc046c753011b07d4046c037011b15a4046c217011b204c131408593fe021601d8085804a02164fe808584a20216505808584ce0216033808580f2021616e8085940e021634f808580e6021603d80858bb2021607d808581e6021608180858f9e0216232808581fa02163378085941202162848085810a023606c8868810b27f4042c9ff010b066c042c085011b04cc046c71f0fed01e6508807993fe01e60cd80798b0201e628f807989be01e616680798bb201e62338079923e01e625780798d3601e645083ee80cf00ec033c26700cf0094033ca0b00cf0234033c69b00cf01ec033c07300cf0b74033ca0700cf019c03cc9ff00f327f403cc25100f301e404cc1230d3d01e64fe807993fe01e60cd807981e601e6081807984de01e606c846680cf27fc033c9fd00cf066c033c5a500cf0944033c06700f3139c03cc3af00f301e404cc09901670f94059c0e301670b8c059ca5f134102661bb809993fa02664ff809983360266005809982ae02660fd809989e202660f48099884602660d5826e80f327fc03cc91f00f32a2403cc21900f3058403c408d93fa02364ff808d8336023632b808d8b02023626f808d914e02361d7808d88ce023648f808d8d3602363dd808d84320236544807982ca09ba01dc2670077009401dc9fd007727fc01dc19b0077002c01dca0100770d4401dc20b0077087c01dc03b00f3284403cc079011b01ec046c0a1011b156c046c49f011b1084046c085011b2304046c4ef011b2704046c1f5011b204c2b44085942202164ff808593fa021610f808580f202162ad808580f602160cd808583860216099808581b602160fc808589de0216499856880f3284403cc9fd00f3066c03cc51f00f30b3403cc13314f500ee005803b93fe00ee4fe803b841600ee2d2803b940200ee1a8803b843e00ee0cd803b865e00ee01d807980f601e6050807992ce01e6033807989ce01e61d7807989d601e634f80798d1e01e6265815080cf27f4033c9ff00cf066c033c103042500ee4fe803b93fe00ee500803b843e00ee005803b841600ee0cd803b8b0200ee28f803b875e00ee1d88212804b27dc012ca0b004b009401dc69b007727fc01dc2670077282c01dc0250077169401dc079007700ec033c00b00cf2804033ca7900cf0964033c23300cf088c033cdef00cf2d84033ca1500cf0b64033c067010b1a7c042c4cd010b048c042c55b010b1764042c537010b01bc042c78f010b24cc042c2f7010b2854042c267010b27fc042ca0b010b239c042c8a7010b397c042c00b010b0d0c042ce4f010b1024042c383010b0194042c941010b02643ce406786ee019e5038067899a1a7a012ca0b004b239c012c03b004b099c012c02500cf019c042c08d010b02143b4408d8d3e023607d808d92d2048a033c02500cf00ec033c76900cf019c042c6c3010b1b942ad406780f2019e505806784ce019e01d8067914e019e012806780ce02164998085908e156a040ca0901031f1c040c817010302144304067865e019e0058067808e019e3b480678e6a019e399806793fe019e11980678036019e50a80679512019e029806780ce020603d808180e6020634f808183d202062638081883e020603780c080cf072c033c5d900cf19bc033c4f700cf13fc033c1311431014e2a08053897e1392012c079004b229c012c03b004b099c012ca0b004b27fc012ce5f004b002c012c343004b2804012ccff004b29e4012ca09004b35fc012c02500a72844029ce4d00a70b6c029c6c300a724c4029c93300a72854029c56500a7256c029c95d00a7118c029c22300a71b9c029c05300cf0964033cdef00cf0634033c5db00cf38c4033c52500cf017c033cc3500cf3544033c067010302cc040c55b01032e2c040c6f10103327c07240679266019e4988067914e019e4ff8067990e019e32b8067884a019e2c080678206019e0a280678f9e019e64f806792e6019e3d380679806019e5c5806781d6199a012ca0b004b099c012c03b004b29e4012ca09004b2804012c9ff004b01e4012c32f004b0204012c06700490206499808192ee0206500808180160206040808d84b20236119808d84460236032855a810324cc040c32f0103229c040c00b0103176c040c5250103017c040c7d30103281c040c11f01030244040c081011b01cc046c69f011b25f4046c68f011b0014046c1e9011b0c04046c78d0815020649980819402020645380818016020632b8081884a020616680818b0202060818081834a0206103808190b6020604680818666020610680818bc602062388081810211ca046ca15011b277c0fe40258016009613380259c9e009661a80259416009653c8025940200964ff80258a9e009672f802596c20096012808d84aa0236105808d84b2023606a808d81a6023664f808d844602360f9808d942a023634f808d8f8a0236091808d8f9e02365c581b4804b2d84012c079004b229c012c00b004b099c012c32f004b1024012c383004b) (q (ReplayFast.packedGroup 6 0x21661a8085994202164fe8085990e02160e580858b0202161e18085809602163ef890e80cf33fc033c00d00cf3284033cc8700cf30d4033c02500cf1f6c033c00f00cf325c033c5ff00cf002c033c18900cf2804033c9fd00cf2844033c59d00cf007c033c81b00cf2e2c033c00100cf2d84033c9f700cf0a6c033c81300cf03b4033c30b00cf2974033c28500cf2fc4033c1a900cf30a4033c17f00cf324c033c5f500cf0cdc033c02900cf205c033c24100cf1694033c01500cf0ce4033c60500cf393c033cdef00cf397c033c34300cf229c033c3af00cf0ec4033c36700cf1f24033c57d00cf2854033c56500cf0824033c3d700cf0f04033c6e700cf291c033cc0d00cf3094033ca2300cf323c033c5f100cf0cb4033ca2700cf3524033c61b00cf0214033c1191199007e508801f902a007e163801f91221022006c00d003f239c505400d942200360c4800d93ee0036006801f86ee007e503803a801b2844006c189001b2804006c9f7001b003400fc01f00cf2024033c81300cf145c033c21100cf0634033c0fb00cf0534033c68f0d3d007e500801f93ee007e0c4801f90aa007e3c5801f8d3e0bda006c00d003f009400fc29b003f204c4be400d99fe0036643800d804a00363ed800d986a0036007800d992e0036005800d82560036508800d93760036441800d993e00362ff800d940200360c4800d84b20036163800d942a0036111800d998e0036305800d8052003600a800d8c1a0036302800d845e00362c3800d80020036049800d914e0036437800d811a0036601800d96c200364fb800d8a9e0036185800d9cbe003642a800d90b6003609c800d8f160036204800d808e0036235800d877a0036505800d9bc2003627e800d94f200363e8800d940e00366a8800d9412003608f800d8cfa003600f800d82f200360d0800d985200360bf800d992600362fa800d8c120036513800d801a019e06180678396019e3f980678206019e145806780ce027650d809d80960276605809d97e202760ca809d813a039e5c580e781ce2a02006ca07001b2844006c9f7001b034c006c0d5001b002c006c073001b0284006c0b1001b1a7c006c30d001b1a3c006412b804a04ae14d812b8b4a04ae544812b8256282a0b0ca1502c3044c3db412b93ee04ae029812b92fa04ae409812b8d3e04ae0ae812b8f2203f62638892806700cc0a740db90260242049c09313710036091800d8f12003618e800d81e60032061c0f301870754061c02b02a5024e4098090810b38c4042c00b010b268c042c4b9010b281c042cd51010b0dbc042ca89010b286c042c71701b50006500800183120006005800184aa00065058001804a00064bf80018b4a000616b800187c6000600080858cd2021654480858c6e02163f880858bb6021629280858fa202163e080858f32021650a8085845602164fe80858a5a02160ae889280032804000c18900030f8c000c0250003002c000c97f00030a6c000c25500030b5c000ca1100030214000c0c3000327dc000c001012727f4049c82101271254049ca15012726ec049c81301271fd42ad4001831200061f180018b4a00060128001951200065088001865e000614d80018b52000600580018002024e45380938812024e1c1809383de024e04980fd8e1a03f64dd80fd902625f2049ca89012727dc049c4f3012715b4049c51701272504049c6a1012706fc4a3400193ee0006039800180f600060c480018b4a00061f18001942200061978001804a000614d80018b5200060c98001831600060058001937e00064dc80018f7600063e4800185a600061ec80018e1a000640e80019026000650a80019412000628b8001846200062b680018236000635c8001870600063478001897e00062638001899a00060e7800181ea00062018001940e0006426800183860006180800182ba000605f800182a200060f48001912600060958001812600060008a1681870624061c00b01872804061c25501871694061c3e301872844061c32f01870094061c97f01870b5c061c0c301fb229c07ec7bb01fb27dc07ec16113f9030e2d280c38016030e0e880c38396030e02380c38bb2030e3e780c381fa030e0b880c3818628220b0c29b02c316a40b0c9bf02c326e40b0c7bb02c30b4c0b0c3d902c320740b0c81302c316240b0ca0902c312140b0c51702c319cc0b0c84d02c31c340b0ca2f0d7102160c4808587c602160128085801602164bf80858536021612a8085941602162d2808593ee021626580858cd2021654480858b92021604281618236058631b816193fa05863fc81618a2e05861c781618efa05864a086a4828b28040a2c00b028b08ac12c411591fe149207ac10b01eb102407ac381140d00e601c80f5833e260a075c81301d708ac075c5a901d7221c46340e58dd2039618580e596e603965b880e5813621ea071c9fd01c706f4071c96d0ab9036e663860681b3206c06cc81d01b3074406cc0bd01b3023c3d540b396e602ce43180b38e02231a04cc4cb0d3d021601280858536021650080858016021616b80859042021624a8085942a02164dd8085902602163fa808480cf35fc033ca0900cf38c4033cdef00cf0d0c033ce4f00cf042c033c067013311b404cc36f0d4d02364fb808d89961a7a042c4cb0235019e50a8067856e) (ReplayFast.packedGroup 6 0xe60008039914e00e64df803980b2062200ac0150073000401cc69b141500561a3801587c600564fb8015914e005601280158f92005650a8015902a005640e80158002005648f801586ce005614d8015801a005600f801587b20056504801580b600561f28015876200561d78015831200560058015802a00e6124803990ee00e63b4803986b600e63818039948a00e65038039951200e617b803981f600e607180398072017604c805d818a1d3202dc05b00bb239c505405b804a016e0c4805b8002016e2d2805b86ce016e1a380598b4a01660c68059951201663818768801b003402cc8e714150036000800d801a016634d8a0a801b00341a44057940e015e02180578b6a1a2a021ca0700872264244403993ee00e61248039831a00e60918039932a00e64fe8039878200e61cb803993621562011c80b065d0036000800d94220036012800d801a008e00580238312008e4d280238812008e45a8023925a1da2006c9f7001b229c006c2d3001b2844006c3b1001b0094006c815001b204c006c00b001b0004006c7c9001b2854006ca25001b2824006c81d001b247c006c00d00470624011c01500470924011c023007327f401cc3c10073122c01cca0b00731a6c01cc32f0073052c01cc0430073017401cc03900af015c02cc2f700b3038c05e403986ce00e65448039801600e6381836a80470004011c02500471ca4011c76900471a6c505401580020056005801584ba005627180158ed2005634d8a0a801b0094006c001001b2844006c00b001b1694006c00d002b03d400ac8b50ed100360c4800d94220036000800d831a00362d2800d804a00361b3800d95120036381876880030004006c8e7141500065008001801a00064fb8001800200560c48015802a008e3bb802381f6008e0e980238016008e0c6802384b2008e0128023803e008e14d802392fa008e4fe8023828a008e0ec8023942a008e0aa80238fea008a00ac00b002b062400aca01002b000400ac18d002b096400ac00d002b229c00ac9b9002b007c00ac7bb002b02444fe4001804a00060068001803e0006500800193ee00060058001853600064be800193fa0006000801584b200560a28015841600562d480158f76005624a8015942a00564988015937600563fa801582d200564218015907e00561c8801581c200560b3801581fa1572000c02500030034000c001002b169400aca89002b19a400aca0b002b18dc00ac7f1002b0fec2924001940200064fb800183120006000801581f600560c6801582461a7a000c02500030034000c01f00032804000c9f70003002c000c29b000325f4000c9fd0003000400ac259002b051400aca15002b1fd42ad4001940200060008015801a00560128015803e005614d80158312005600a803992fa00e64fe803980ce00e640b8039941200e640e8039801600e62d28039848200e62ce8039951200e63348039941600e602f80398c6e00e650380398fe200e608f80398bb600e629280398fa600e63cc8039942a00e61e08039881600e61808039807201660f4805980b2016e042805b9262016e252805b88a6016a042ca09010b26fc042c587010b1294042c429010b175c3fe40679402019e01280678536019e0068067803e019e00580679372019e16380679376019e498806792f6019e50a80678b0e019e4be806793fa019e4418067892a019e1e080678b4a019e1ad80679416019e08a86a0803f204c00fc933137100560128015853600565008015801a00564fb8015831200560058015914e00561d780158762005640a801587ca00561b38015923e00563e48015902600564c98015942a005600a801f8f76007e441801f86b6007e2d2801f9416007e3f8801f8cd2007e292801f894a007e1d1801f8bae007e275801f8cde007e352801f9362007e24e855c802b036c4fe400d801a00564738a0a801b2804006c00d002b27f400ac00b002b284400ac189002b005400fc147003f08ac00fca15003f063400fc0fb003f27dc00fc01f00cf2024033c81300cf048c033c7f50ab9007e508801f902a007e290801f90aa007e0ee801f8f16102200ac8d3002b009400ac00d002b27f400aca11002b280400ac9f7002b062400ac00b002b0a6c00ac015003f096400fc883003f082c00fc145003f16a400fc9bb003f0d9c00fca15003f204c00fc01f00cf0a04033c78b00cf0cbc033c4c900cf282c033cab700cf043c033c69d00cf1934033c90100d1007e4fb801f8812007e1c1801f83d6007e3c480ea802b009400ac29b002b33fc00acc87002b30d400ac7db002b003c00acc97002b005400fc00d003f328400fc5ff003f0ce400fc605003f062400fc9fd003f0a1400fce4f003f284400fcdef003f2d8400fc9f7003f397c00fc00b003f0d0c00fc5a5003f167400fc01f00cf206c033c81700cf204c033cb8b00cf2824033cd7f00cf03b4033c30b00cf2974033cbf100cf06a4033cc2900cf05fc033cc9300cf17d4033c33700cf00a4033c067010b1024042c047010b0e0c042c3c1010b0f1c042c039010b2a24042ca15010b1e74042c0b3010b1f14042c209010b291c042cc0d010b3094042ca23010b323c042c5f1010b0cb4042ca27010b3524042c61b010b0214049c07b012707a4049ca5b0127286c049c04b01271074049c50d09cd))))) (q (q (q (ReplayFast.packedGroup 6 0x19e37d80678712019e2de80678cde019e35280678726019e3e9886680ab0eb402ac8a700ab1ecc02ac05f00ab281c02ac33100ab0ee402ac3b700ab27f402aca8900ab006402ac63700ab0ea402aca0900ab1fc402ac6fb00ab10a402ac5bd00ab1b0402ac66f00ab1a9402ac7d300ab0e0c02ac83300ab099402ac49d00ab1df402ac1bd00ab01d402ac55d00ab13ac02a405d940201760c6805d871201761ca805d818a15ca02dc00100b70eb402dc8a700b727dc02dc33100b70ee402dc3b700b7005402dca0100b7002c02dc25900b7063402cc7b300b3017c02cca0700b327f402cca8900b3006402cc63700b30ea402cca0900b31fc402cc6fb00b310a402cc5bd00b31b0402cc66f00b31a9402cc7d300b30e0c02cc26500b3127402cc77d00b301d402cc65f0ab9010e3d980438612010e450804387522a22006c001001b002c006c8e7001b0edc006c3ad001b229c006c015001b2804006c9fd001b2854006c145001b08ac006c18d001b010c006c119001b13ac006c00d00b300243f840438086016644b8059914201661d48a88808727f4021c00d00871b04021c19d146d009650580258002009600c802594120096195802591ce00961ab8025892a009653580259386007e116801f909a007e04780be8033282c00cc7c7003323a400cc4ed003319a439d40178732231200ac9fd002b000400ac015002f005c00cc9ff0033106400cc4170033006400fc0f3003f040c00fc01f004b138c012c21f0dbd007e4fe801f89d6007e0cd801f84de007e171801f8e3e007e277801f914e261200cc9fd0033139c00cc019003f206400fc251003f047434f40179416005e000801793ee005e00a8017802e007e07d801f8206007e2ec801f93fa007e34d801f88ce007e553801f8ed2007e50a801f8e5a007e37b801f91ce007e1e1801f89d6007e33b801f8cde007e1e7801f885e007e31b801f89fe007e02b801f9126007e25f801f8a8a156200bc015002f27dc00bc9fd002f000400bc017003f072c00fc1d3003f01ec00fc073003f0b7400fc19d003f1a7c00fca07003f282c00fc9fd003f1a6c00fc467003f2a9c00fc769003f285400fc5a9003f1bd400fc6f7003f07a400fc087003f1c6c00fc3d1003f0bdc00fc765003f222c00fca09003f23a400fc507003f1d745434017802a005e00080179416005e1d68017914e005e27780178bbe005e1dc8017876e005e2438017940e005e34d8017915a005e4fe801788ce005e3b480178dea005e37b801789d6005e1c4801787e2005e3478017848a005e4fe80178f7e1d9200aca0b002b27f400ac001002b002c00ac331002b005400bc103002f1a6c00bc017003f27fc00fc19b003f094400fc01f004b1154012c5d113cd007e4fe801f8002007e473801f875a007e0e18078802f03ec00bc8e7002f1a6c00bc103002f03cc00bc5d9002f0eec00bc347002f1da400bc677002f285400bc5a9002f18dc00bc7f1002f177c00bc455002f04dc00bc3c3002f149400bc3cf0e8500564fe80158002005600a801793fe005e28f80178336005e273801780f6005e4538017875a005e40c80178d3e005e08e801784a22a0a00ac9f7002b000400ac331002b27f400ac00b002b005400bc455002f07c400bc2dd002f213c00bc69f002f281c00bc4bf002f131c00bc017003f1a6c00fc769003f2a2400fc72d003f18dc00fc893003f1fc400fc7c10bb9005e4b480178736005e1ca8388802b000400ac331002b27f400ac00b002b229c00ac3ad002b0edc00ac5df002b13bc00ac731002b228400ac69b002b239c00ac3bb002b0ea400ac467002b1da400aca15002b16a400ac35b002b005400bc7dd09d900564568015951200564b480de801b1b04006c383001b1d0c2924001801a000600080158d36282a006c025001b003400ac017002b007c00ac001002b0a6c00ac189002b010c00ac769002b1cb400ac72b002b005402cc5d900b303ec02cc28b00b319dc02cc66f00b318dc02cc4ff00b3286402cca0b00af1fc4098404393ee010e2a18043897e046a00ac189002b0054021c04300af000402bc9f700af003402bc02500af1da402bc5a900af1ca402bc9fd00af1cb402bc88100af005c02bc29b00af007c02bc00b00af074c02bc1cb00af067402bc1f100af0b7402bc69f00af059c02bca0700af1a3c02bc4c700af015c02cc25d00b3048c02cc88500b3053402cc0b100b302bc02cc1e300b30a0402cc37500b31c6c02cc52f00b30b3c02cc4af00b31be402cc74300b3282402cc98100b324c402cc6a100b301c442e405792d2015e50580579512015e31b80579126015e3f880578f821732021c00100870d1c021c69b141500e633b80398c6e00e6021803980ae00e64988710802f239c5054015801a005600a801787f2005e1408017914e12ba00ac001002b005400bc69b1415005600a801791ce282a00ac059002b00e400ac025002b229c00ac3d9002b005400bc00d002f282c00bc349002f229c00bc9b9002f207400bc01f002f035400bc0d3002f024400bc9fd002f12bc00bc731002f22b400bc8a1002f005c0934011802202f202cc05900b7239c5054059807201664538059868e016601280598f92016650a805980020166005805987ba016643b89fc807300e402cc8e7141500e61a38039804a) (ReplayFast.packedGroup 6 0x103c014c40d005307a4014c4eb00531c6c014c3d100530544014c42f00531a3c014c0830ab9007e4fe801f8002007e007801f9416007e198801f802a007e500801f8016007e12a801f92fe007e16b801f825e007e2d2801f911e007e50a801f86ae007e012801f803e29aa012c357004b282c012c001004b0054012401f942a007e0e9801f8396007e03d801f9412007e537801f9036007a012ca01004b1f1c012c0c9004b110402e401f803e29ba007c00d001f000421b400d802a0036500800d93fa0036000800d80160036006800f93fe003e1a8800f8416003e0cd800f843e003e24f800f8f36003e050800f812e003e0ea800f83a2003e099800f8772003e38f81e8801b003c006c00d004b03ec012c103004b03cc012c5d9004b0054012ca01004b27f4012c9f7004b0004012c00b004b282c012c331004b1154012c8e7004b0064012c573004b2824012c393004b13ac012c203004b08fc012c0250053263c014c029008700cc021c5a90087087c021c241008700e4021c931008724cc021c9b500871104021c0e10f1d00e610f80398b5200e64c78039938600e60338039940e00e638d80398f1200e6075803992a600e64438aa08067263c019ca0b00672804019c259006713d4019c89d006719bc019c711006729ac019c629006718dc019c4ff00672284019c6a50067270c019c05700671df4019c49d00672024019c06900671574019c533006714f45504029931e00a611f8029941600a600a8029940200a64fe802993ee00a60a28029845600a61e780298b4a00a63378029807200a6388802994d600a645080298d4a00a64e18029808600a63be8029893a00a64048029823e00a64d8855c804b080c012c23f004b282c012ca01004b002c012ca15004b0514012c22b004b1694012c055004b1c44012c8a10a49006607d8019941600662ec8019802a00664fe801980020066005801984aa00660978019893200660128019828200660a1801982e2006650a80198f9e006602f801986ae006600c8029807200a63888029836e00a605f802994d600a65048029914200a635280298b7a00a613280298fa600a61648029808a00a60308982801f0004007c3ad001f229c007ca0b001f003c014c8ad095d003e000800f8772003e4fe800f802a003e500800f8016003e006800f8bb2003e07d800f8386003e505800f93ee003e1d6800f91ce003e012800f96c2003e069800f81aa003e718800f9c9a003e453800f99fe003e643800f986a003e650800f8206003e079800f8686003e03a800f8456003e10f800f844e003e120800f942a003e32e800f9452003e503800f9aa2003e3ed800f801e00a664b80298bfe00a61428029980600a60cb8029985200a60bf8029992600a62fa8029866e00a60148033998e00ce3048033944e00ce6a480339abe00ce38c80338f8a00ce07280339bde00ce53c803394de00ce50480339afe00ce40d8033902600ce5c580338afa00ce521803394ba00ce1048033939e00ce5f88033948e00ce3338033981600ce2c180338bde00ce025803385f600ce2c28033943600ce2c6803384e200ce6a2803384ee00ce6ad80339aee00ce0288033820a00ce3ef8033822e00ce40080338e3600ca03ac01500eb003403ac0fb00eb280403ac00b00eb000403ac5d900eb282c03ac3ad00eb239c03ac1b900eb229c03ac25900eb13d403ac13300eb0b8c03ac38300eb1b0403ac89700eb228438840259066009624c866e801b27f4006c00d004b074c012c19d004b069c012c9f7004b0004012c1cb004b1ddc012c07b004b139c012c015004b2804012c00b004b282c012c331004b1154012c8e7004b01d4012c02500ef29e403bca0900ef005c03bc39300ef080c03bc23f00ef01dc03cc5a900f308ac03cc49500f3090403cc12500f3285403cc85100f3149c03cc6fb00f3168c03cc805140d01de0058077800201de006807793ee01de5058077866201de00a8077940201de4fe807783a601de0e5807780f601de47380778eee01de22a807780ea01de53c8077941201de00b8077833a01de1c98077840601de11f807789d601de27a807780be01de5448077940e01de31b8077888201de38d80778fe201de37d8077926201de0a880778a4a01de35280778d1e01de02a80778efa01de2ae807780b201de2b480ca804b282c012ca01004b0004012c00b004b0b5c012c12f004b1264012ca15004b009403bca6b00ef206c5374075873e01d62b98a08801b00345054067942a019e10f80678b52019e24a806794de019e409806780ce01d6463807592a62a82033c41300cf1574266400d800200362ef800d915a003202ec4ed00bb23c402dc50700b71bec33a4055942a01560eb8742801b27dc006c001001b0cc4006c00b001b27f4006c015001b239c006c3ad001b0edc006c8a7001b2804006c00d00ab169402ac4f500ab1a7402ac69100ab051402ac5a900ab285402aca2900ab1ecc02ac18300ab281c02ac05d00ab221402ac1d900ab075402ac07700ab0b0402ac18500ab125402ac7e7138500364fb800d80020036198800d93fa003600a800d91ce00361db800d875a0036453800d9402003602f800d940e003600680558f66015602d805580ba015654480558032015602a80678c6e019e1d480679412019e12080678fe2)) (q (ReplayFast.packedGroup 6 0x2600a800993ee00265058009801200663e3801991d2006600c8025942a009601280298d3a00a6348802989ae00a63b58029956e00a64038029902200a641f8068803327f400cc0fb0033141c00cca0b003323a400cc5d90033280400cc1450033103400cc5a500330f0c00cc0c9003319d400cc23f0881002600f800981f6002650580098086002634880098d3a002600a8009940200260008009801600264fe80098032002612a800993ee0026007800990de00262ec800991ce002601480098456002650a8009806600262d48009866200260068009925200261b1800980720026004804580e2011603f8045808a01260e88049815e01263ab8184808b2854022ca09008b069c022c6bd008b18bc022c725008b2284022c931008b1a94022c265008b0b2c022c7d3030900e600a8039940200e60008039801600e64fe8039803200e612a8039801a00e60078039803e00e607d8039941600e602180398d2200e634e803993ee00e643780398bb200e6504803991ce00e60148039845600e650a8039806600e62d48039866200e6081803981e600e61b1803989d600e638d80398f1200e601c804583a201160578045816a011613280458876011626081848073005401cc0010073003401cca010073003c01cc9290073007c01cc9fd0073282c01cc9f70073239c01cc02900730f0c01cc0190073040c01cc4eb007303cc01cc23f0073069c01cc22b0073285401cc5a90073168c01c4043802a010e50080438002010e4fe80438032010e4fb8043801e010e00f80438bb2010e07d80439416010e504804391ce010e01480438456010e50a80438066010e1988043801a010e079804386ae010e02280438ba2010e12f804383b2010e21d8043909a010e021804980fe12da022c001008b0054022c00b008b27f4022c019008b0954022c9f7008b007c022c5d9008b03ec022ca0b008b2824022c8e7008b2804022c029008b08ac022ca15008b00cc022c331008b0034022c045009302bc024c049009701c4025c07f10d501264fb8049802a01265008049803e012607d804994160126473804993fa012600c804980520126081804981e601262758042808b27f4022c015008b0004022c00f008b007c022c0fb008b2824022ca01008b00a4022c22b008b2854022c5a9008b0034022c363008b282c022c8e7008b0d5c022ca6b008b2134022c0d914dd010e1158043942a010e53580388033005400cc0010033003c00cc01f0033282c00cc8e70033280400cc02900330cc400cc241003100ce5058033940e00ce4558033899a00ce16f803382b600ce3e5803380be00ce0f28033821e00ce34e80338ee200ce42b8033956e00ce418806880530004014c00b0053007c014c0fb0053003c014ca0b0053239c014c9f700530cc4014c01500530034014ca0100530964014c2d7005313d4014c18b0053064c014c141005304cc014c1430053034c014c05f00531f3c014c029006728540194029940e00a6504802993fa00a62078029881a00a61e1802982c600a61e78029836e00a60cf8029885e00a6014804383d2010e176804384be010e00880438fa6010e14780438a16010e1d283688023281c008ca0900230a94008c27b00230134008c011059100a6503802984fe012200fc9fd003f003c00fc1cb003f074c00fc015003f280400fc9f7003f282c00fc777003f007c014c12100530114014c22b0053149c014ca1500531694014c18d005323a4012401f803e00a64fe8029801e00a64fb802983a600a600a8029940200a6014804383b2010e021804b8482012e091869e8087002c021ca0b00870054021c8e7008727dc021c77700870954021c59d00870544021c68f0d3d00a65048029941600a64fb8029800200a64fe8029801e00a60e580298eee00a603d802983a600a60cf8029833a00a60068029802a00a65008029801600a612c8029828e00a62d2802991ce00a602f8029940e00a644580298052010e50a803384b200ce2d2803386ae00ce01980439512010e31b86fa803f27f400fc001003f003c00fc1cb003f27dc00fc777003f282c00fc1d3003f069c00fc00d003f005400fca01003f24a400fc363003f007c021c043009716a4025c22b00970904025c1d90097149c025c15300970554025ca0700970a04025c68f00971f2c025c69500970794025c55d0097215c025c1cd00971dc4025c773009705f4025c4410db1010e00a80438002010e00680439402010e007804393fa010e0e5804393ee010e3bb804380f6010e505804383a6010e0cf8043833a010e005804384b2010e2d28043831a010e02280439412010e021804b91ce012e02f804b940e012e445804b8052012e50a8a6a808b0054022ca01008b002c022c9fd008b0004022c259008b0634022c5a5008b282c022c1cb008b01ec022c1d3008b067c022c00d008b1f1c022c8e9008b0b3c022c4ed008b0324022c025008b1dac022c897008b1104022ca15008b0ccc022c05b008b103c022c8f7008b07a4022c3d108e1010e00a80438002010e00680439402010e007804393fa010e0e5804393ee010e3bb804380f6010e005804384b2010e0c680438b4a010e50580438662010e0e98043833e010e0ce80439412010e473804380be010e50380439116010e014804380b22852014c9fd0053) (ReplayFast.packedGroup 6 0x1e22a80079412001e1c980079512001e1e18007877a001e1e38007942a001e4fe8007931e001e34f8007897e0582002c001000b0024002ca11000b0eb4002c9fb000b002c002c8e7000b0cbc002c047000b0cc4002c015000b0014003c2d7000f0064003c073000f01ec003c1e9000f2804003c5a9000f1024003c383000f069c003c1b7000f0774003c9fd000f13cc003c69f000f1a3c003c151000f17f4003c007003f049400fc6fb003f0094337400783ba001e4fe80078402001e22a8007849a001e53c80078f5e001e5048007800e007a012c507004b1414012ca09004b0044012c017004b115400fc393025900661d68028800b0054002c001000b002c002c9fb000b0024002ca11000b0eb4002c8e7000b0cbc002c047000b1024002c9f7000b00a4002c0050033074c00cc5d90033006400fc9ff003f04f43374019916a1da2002c001000b0024002ca11000b0eb4002c8e7000b0cbc002c07b000b01cc002c1e9000b001400cc019003f106400fc19b003f27f400fca89003f1a7c00fc769003f14b400fc97d003f21dc00fc15d003f131c00fc233003f044400fc813018100664ff8019916a1da200ac001002b002c00ac9fb002b002400aca11002b0eb400ac8e7002b0cbc00ac331002b011c00ac9f7002b1ffc00ac101002b01cc00ac1e9002b005400cc2f70d3d00565008015875a005600a8019941229a200ac39f002b115400ac40f002b106400aca15002b031c4ff401180c6004605f80118a1219ba007c59f03d10026004800f93f6003e4fb87768013282c004c00b00130004004c00f001327fc004c01100131044004ca1500130d8c004c0250013002400ac015003313d400cc5290033089400cc919003320c407f4015800200564fb801591ce00560048015801e00564ff8015802200562088015942a00560128015802a00660c68018802b002c00ac001002b005400fc9f7003f239c00fc01f005b003c016c9ff005b0044016c411005b2854016c009005b0964016c019005b0804362401f8002007e004801f801e007e4ff801f8022007e208801f80362852008c9f700230004008c3310023002c008c8e700230054008c45500230094008c00f002327fc008c009002300cc008c011003f255400fc02d003f096400fc55b003f08cc00fc223003f007c01cc06500730e7c01cc06f007324cc01cc8550073262401cc921003100b6004802d806600b6008802d93ee00b6473802d804a00b62d2802d831a00662ad80198a6e006603780198f1e006649980198d3e006634280198942006624e866e802327dc008c00100230cc4008c00b0023239c008c01500231154008c0250023003c008c9ff00230024008ca150023088c008c463002326cc008c4f500230964008c0d50023034c008c0190023062c008c01f002329e4008ca070023005c008c393002301bc008c85b00232154008c7d300230044016c777005b0284016c69f005b127c016c68f005b06dc0164011940e004650a8011801600460e58011828200460a18011878600463e78011802200e615f803984be00e605e8039866600e62788039879a0d3a019c9f700670004019c3310067002c019c8e700670054019c45500670094019c00f006727fc019c00900671a6c019c01b00671da4019ca1500671cd4019c7330067007c019c05300670e7c019c01700670e4c019ca89006701bc019c79100672154019c7d100672864019c5a1006718f4019c23f0067249c019c1a3040500b6005802d83a600b60d1802d840600b638d802d80d60542014ca91039500962338a0a803f282400fc3d3010100560058015801e00564ff8015914e00560048015800200561d6801590fe005650a8015882200562f2801587720056505801588ce005611180159366005609480158666005642d806e801f27dc007c009001f282c007c00f002b135c00ac807002b204400ac5170ab5003e505800f93ee003e004800f91ce003e2ad800f8a8e003e29d800f8a6e003e00780158bb2005607d80148033133434f401580a600561f680158f22005642a80158fa200564498014801f27dc007c009001f0004007ca09001f2474007c00f0033156c00cc53b0033014c00cca0b0033002c00cc32b0033239c00cc1d30033069c00cc77700330b7400cc69f0033281c00cc68f0033131c00cc01f00330d8c00cc20f0033009400cc0530033282c00cc06f00330064014c791005313d4014c893067900965048025865600960c68025873e009642e8025818a009617b8025805a1c6a00fca0b003f239c00fc455003f0e4c00fc39f003f006400fc5a5003f05d400fc14d003f00ac38d40199416006654480198c6e006644980198fe200663e085bc801f0004007c9f7001f0024007ca0b001f229c007c3ad001f177c007c8a1001f003c00cca0b00331cc400cc0fb0033156c00cc53b0033176400cc3a90033234c00ac053002b01bc00ac671002b0a2c00ac677002b1e4400ac0cf002b1a4450c400f8002003e004800f9416003e2ef800f9142003e456800f875a003e453800f8e62003e48e800f9032003e1d4800f801e0056267814c801f234c007c5a5001f0634544400d8d3621da004c00100130054004ca0100130034004c009001f27fc007c929086d002600f800981f600262ec8009800200260078009801a))) (q (q (ReplayFast.packedGroup 6 0x9e37f80278816009e17680278546009e4ff8027809e13c2012c9f7004b133434f401f8002007e34d801f91ce007e011801f93ee007e1a4801f868a007e3c3801f94d2007e34f801f9412007e486801f899a007e503801f8602007e181801f85ee007e091801f9512007e0e2801f8dfe007e4ff801f89e2007e1b980bc801b2074006c331013d00164fb8005800a00364fd8776800b007c002c015000b239c002c001000b119c002caa7000b0d14002c00d000b2854002c9fd000b24ac002c005004b174c012c6d3004b1bfc44e401f803e009600a8025800200962e98025800200961a2802588ce009647380258d36009636980258cde009633b8025820e0096088801989c6006634f80198ab600660668019812a006603e8019803200963e080259202142a00cc0e9003327fc00cc1af00331b5400cc0dd00331d5400cc2e900330a5c3ac401593ee005600080158d3600564738015926a005600a8019803200960058021800200864fd80218b8e008634d8021816e132a00cc8a70031005600a802191ce008634d8021803e00861a480218f0e00864fb80218d3e00860108025940e009652b82f680430004010c9f700431a7c010c86d00430dfc010c0fb00431364010c0230299007e4fb801f803e00861a2802189c6008634f80218e1e008626589fa803f1a6c1a340198b4e006608488dc802b000400ac5d3002b005400cc9f70033000400cc8e700331a6c00cc677003319bc00cc94500330d1400cc1110033156c00cc69f0033033400cc095003301f400cc13100331e4400cc7c100330a0400cc9b50033215c00cc847003320fc00cc9fd0033057c50a40158d360d1a008c5d30895002e453800b926a1002004c1af13fd001e40e8007888e26e2002c18d1255000e4ff80038336000e10f824280030234000c00900032844000c9fb000327dc000c00100070ddc001ca070007133434f400180060006039800180f6000600280018b4a00064fb80018002001e00480079422001e1d6800793f6001e00580078812001e02380078022001e0f4800783a6001e1918007800e00561e1801580320056504801594f2282a003c06d000f1e2434f4003800a000e2d2800393ee000e00080038012000e5088003875a000e4fd80038016000e0e5800383a2000e01380038bb2000e0d38003800e000e500800384b2000e2d4800380060056140801586ee00563c5801586da005626480159416005650380158e8e005642a80158662005626680159412005634a8015872600560dd801588aa00564da801586c6005610086508007282c001c00700072804001c00b00070014001c5a500070964001c5a9000727dc001c00100070024001ca1100070eb4001c1d10007069c001c40900070e0c001c1dd000713cc001c4010007011c001c9fb0007072c001c331000700ec001ca0700070c0c001c003002b07a400ac015003f00640d84015820600562d28015825a00563c4869e80072844001c3ad00071024001c1dd000716a4001c1a700070e0c001c4f300071694001c003002b007c00ac0150361007e1b1801f8586007e2d7801f88be007e48c801f942a007e42a801f8722204a00ac103002b0eb400ac455002b0e4c00ac12d002b1e2434f4007800a001e34d8a0a800b282c002c9f7000b0004002c009000b2844002c3ad000b27ec002c00b000b239c002c32f000b1024002c047000b0cc4002c015000b0014003c007003f01ec00fc073003f028400fc1e9003f007c010ca0100430084012c1d3004b0094014c419005329e4014c45500532824014c39300530f0c014c06d00531a7c014c78900530904014c21700530874014c639151100964fd80258bb200961c18025875a00964ff80258cde0096283802589fe009627b80259412009600c8025878600961de8025878e009650a802593fa009634f8025897e00964c7802582c22a22010c1b7004327ec010ca1100430cbc010ca7900432844010c3ad00431024010c9fb00432824010c69f00431a3c010c4cd00430544010ca07004300ac010c06d0043222c010c0190405007e003801f80f6007e005801f8002007e004801f9422007e1d6801f93f6007e473801f865e007e023801f80e6007e0f4801f800a007e050801f93ee007e204801f88ce007e124801f849e007e008801f803e008615e89fe803f22d43b4401987261052008c1b70023048c34f40078002001e00480079422001e1d680078016001e4fd800791ce001e197800793ee001e00a80078662001e20480078396001e0e880078bb2001e0d38007800e00460088019812e00663e7801994f2006605e8019921a2822008c5d900230eb4008c00b00231f3c008c66f00231424008c0bd0023026c008c06300231154008c13700230f0c008c3bd00230f1c008ca15002322cc4fe40078002001e00580078012001e5088007875a001e47380078662001e2ec80078f9e001e33780078a12001e05e80078042001e1868007940e001e266869e800b0054002c001000b0024002ca11000b0eb4002c00b000b27ec002c8e7000b0cbc002c409000b0cc4002c047000b27dc002c019000b01ec002c073000b07a4002c005000f074c003c5d9000f001c008c9ff002304f433740078bb2001e1c18007875a001e3e780078cde001e00880078a0e001e27f800789ee) (ReplayFast.packedGroup 6 0xee2d989fa806f27dc01bc4d50d3d005600a8037800a280201ac0010ba5000e01b80028067169407a403182262852001c031000500ae0028882804f1f64000402593ee009629d80258d3e009604a802590aa00963c880258fa215e200ac8e7002b009400ac001002b24d400ac035002b0054013c81b004f270c013c02700571694015c18d06e5009e0008027926a009e002802784b2009e1d38027892a009e4ff802793fa009e35480278da6174a012c9fb0d2500564fc8015800200560028015926a005601a8015802a0096012802791a2009e4e180278fc2009e0ef802784b2009e2d28027804e00ae2a889fa804f27e4013c025004f2344013c001004f24d4013c035004f0014013c015004f270c013c7e1004f0964013c5a5004f079c013c18d151100964fc80258002009634f80258d1e009600a802590aa009649a8025804a009e2aa8027804e00ae140802b914200ae44b802b924200ae48d802b922600ae102802b8b7e00ae39186d2804f27e4013c001004f24d4013c573004f2824013c015004f13f4013ca07004f156c013c85b004f00d4013c989004f12bc013c8e7004f26e4013c9c3004f0cc4013c587004f271c013ca15004f174c013c88b004f00f4013c6d3004f1154013c1a7004f1b74013c44d004f0e4c013c027005709bc015c11913f900964fd8554802b27e400ac02b002b000400ac935002b00d400ac03b002b169400ac8e7002b001400ac813002b202400ac5d3002b2a2400ac015004b095c012c5a9004b0e9c012c9f7004b27fc012c6d3004b1c34012c6b3004b076c0194015800200562e980158b4a0056120801593ee00562ad801592fa0056369801593fa005606e801583da005623d8015804a005600a80418a9601060b7804190ae01062588041931201061e080419142010648a8041942a01061e585b68077001401dc0010077096401dc5a900770e9c01dc8130077202401dc55b007725f401dc9fd0077010401dc4950077104c019402b93f200ae40e802b800200ae49a802b806a00ae002802b808e00ae0c6802b81f600ae473802b805600ee01d80498ae601265048049902601264048049847201264be8049861e01260aa8049829a01264fe8049895e012608c8049872e01261fc804986da01263dd804990ba01260448454808f27ec01dc9f70077132c34f4035808e00d64fc8035806a00ee240803b88fe00ee40d803b937200ee257803b9236215201ac047006b27e401ac81b006b00d401dc8e7007726e401dc483095d00d644b8035914200d6023803593f200d650a803591ce00d60258035840a00d64558035940e00d64568035806a00ee1be803b8da600ee083803a806b27ec01ac18d006b27ec01ac0fb006b0a0401ac039006b053401ac03500931414024404b9316012e40d89c280931714024c6d30093043425640478026011e023804993f601260c6804981f6012634f8049847201260a68049807201261fe84ae808f1a7c023c9f7099501163e38045902e2152021c86d13ed010650080418456096201dc50500771bec33840398d1e00e614080398c2e0532019c7ad142900b6505802d8f8e2392015ca010057063412c40298ac62842013c9e913f9001e4538006804b05b42ad40238f96282a008c01113fd00864fe802193ee00862a080218966008605386b8803f27fc00fc1ad0f3500160028a0a80370e4442b40198706006635980198d52006617288c6802b225c4614011942a004635880118d66028a002c001000b174c002c001000b239c002c00500232844008c011002b005400cc9350033000400cc69b00331b4c00cc0d700331ac400cca850ced005600880158002005600280159422005649a801591ce005634d80158da6005606b80158cde005633b8015868a00560888015820e0062008c69b068d00160088005800a0056009801591ce005634d8015802a006e129801b8902006e241801b8176006e50a801b9376006e04f801b949a1da200ac69b068d004600280118026004647380118d3600462338011868a0046125801184a600462408011942a00463978011803600464ff801193fa00460cd80118022005604b8015803e00560568014803f0fac00fc07b13410056002801593ee005634d80158496005623380158902005650a8015803600564fe8015868a0056397801593fe00560cd801591ce0056009801584a600560088015812e0056010801581560056054801592de005600a801f914e007e00f8023880a008e1e4851880430fa4010c0411341007e34d801f865e0082008c35f0023004424f4015800200562408015942a0056397801593fe00560cd80158496005618b8015937e005624f8015935a00560e4801580f6005616e801589e20056140801582b2281a008c4311299003623a86ca800b27dc002c005001b27ec3bb400580020016002800d8f0e0036473800d8046003600680118bb200462e3801184720532006c001001b1a6c006c005001b239c006c9f7001b0d24006c345001b1e1c006c015001b1b4c006c00d0023007c008c02500231a7c008c02700230044014c7cf0245009e0008027838a048a008c00100231b4c008c02300231a6c008c2f700230044013c9590cdd004650380118d36004600080118d1e004617b80118246004600880279512009e0e380279412)) (q (ReplayFast.packedGroup 6 0x4006c943001b2514006c005001b2804006c5a9001b011c006400b8f722852004c0050013002c004c001001324d4004c8a7001300bc004ca070013042c004c3830013002400bc5a5002f00cc12c40098012005e50580178016005e0008017926a005e4538017805e005e50380178216005e018801793fa005e4fb8017804a005e5088017928a005e1f1801792fa005e1ae801794f2005e2ad8017827e005e40480179412005e42380178756005e1958017942a005e1de8017877e005e00c8017802e008622a80218e0a00861cf8a888013002c004c9fd00130004004c9f7001324d4004c8a7001300bc004ca070013042c004c38300132514004c3e300130024010c56d00430084016c9ab108d00861f18021801600860128021941600860008021926a00864538021805e00865038021821600861c18021806200864fb8021928a00864fe8021801200862b6802180ca008629b80218a8e00861f68021803200865088021877e00861de80218a760086010802d937600b6020802d90b600b63c8802d802e00b63e8802d82fa00b64498726802f002c00bca0b002f000400bc935002f229c00bc02f002f281c00bc10b002f0e0c00bc033002f284400bca79002f0cc400bca09002f115400bc017005b0e4c016c203005b1f5c016ca3d005b0c0c016c0a105d900662c38019882226ea004c00b001327f4004c0010013282c004c9350013229c004c02f0013281c004c10b00130094004ca110013250c004c94500130f8c004c01900131aac004c6ad00130034004c3bf00130024016c587005b1044016c923137500260008009801200b6005802d926a00b6453802d805e00b6503802d821600b61c1802d806200b6019802d93fa00b6508802d894600b610b802d814200b6052802d860600b6176802d821200b60168a08801b003450a403393fa00ce0008033800a00ce500803393ee00ce4a280338b5200ce023803380ca156a018ca0b00630004018c9350063229c018c00500632804018c02f0063281c018c10b00630e0c018c00b00630094018c9fd0063250c018c94500630f8c018c257006316a4018c04700630934018ca15006300c4019c47500670814019c04d0067292c019c525006726ac019c6ad006706cc019c9f70067211c35d4031940200c612b80318b5200c60858031870600c64fe8031800200c63558031869a00c64fd803191ae00c607784f2805f282c017c00b005f27f4017c001005f2514017c7cb003f00d400fc9f7003f145c2ad400b8002002e49a800b9422002e453800b87c6002e002800b9402002e005801f8782007e0af801f80a6007e085801f8b4a007e1c08a0680172854005c00500172804005c001001724d4005ca110017250c005c9450017229c005c3e30017002c00fc10b003f102400fc18f003f281c00fc381003f282c00fc5a5003f1f2c00fc259003f1b6c00fc057003f006c00fc8f9003f1adc227400b8002002e002800b9402002e50a800b926a002e508800b87c6002e1e4800b8062002e015800b8b0e002e24a800b931e002e4d4800b8b4a002e4ff800b90b6002e4e5800b803e002e01d800b8a5e002e503800b801600be181802f8336085a00fc031003f285400fc005003f280400fc033003f26a400fc85b003f272c00fc845003f20fc00fc843003f000400fc855003f263c00fc935003f284400fc02b003f169400fc495003f161c00fc3c9003f035400fc0d3003f0f8c00fc6d1003f227400fc66f003f034400fc0b9003f27fc00fc01f005f1694017c001005f24d4017ca11005f0f8c017c52f005f12e4017c4ed005f002c017ca07005f2824017c303005f0c84017c1e9005f13c4017c215005f0c74017c02f00b318b402cc553055500c60008031870600c60028031940200c602c80318b5200c612c803180ba00c62e98031800a00c650080318b5200c60a3803187c600c650580318b4a00c644e80318cde00c605c8031942a00c62ad80318d3e00c60748031812a00c606680318062022a02ec9fb0aa9016650a8059800201664a1805986f2016602c805d88ea282a02cc05900bb27ec2aa4059800201664a28059942a01661c18059876a01661c88059800a016650080599416016602c805d84b201761f1805d86f20176481805d8b4a017635b805d90620176421805d831a0176078805d81de017607c805d8b7e0176298805d8c62016e0b3805b89fe22ea02cc00100b31adc02cc18700b3001402cca0100b3250c2274033942a00ce0028033940200ce0008033926a00ce5088033928600ce4a2803386a200ce12b803393fe00ce2d48033892a00ce019805986f2016600c805991da0166317805988ea282a019c00500670004019c93500670954019c8a700670f8c01940578e7a282a00ac005002b005402bca1100af014c02bca1500af27fc02bc98f00af106c02bc05700b3052402cc8c700b305bc2ad40579152156a02ac9f700ab0f142ad40539402014e2408053808e0962028c5390269013e42a804f90260102026c5a9009b011c407404b802a282a004c6b50011012609d896a808f08ac023c223004901064be803590aa00d60b98856804b282c012c035004b0004012c9fd004b27fc012c6a9004b1b4c012c945004b0004012c9ff004b1aa4012c55b004b25f4012c809004900ee2d2803b831a) (q (ReplayFast.packedGroup 6 0x27ec000c04b00032844000c00300030004004c00700130964004c009001f0f8c007c9c3001f2154007c587001f00ac007c7a5001f1e2c007c9fd001f1024007c97d001f08e4007c0f7001f053c007ca0b001f01b4007c045001f0cc4007c3c3001f2824007c39308a900060038001807a0002003c005000f012c003ca11000f2804003c003000f014c003ca15000f002c003c013000f0964003c009000f0f8c003c7bb000f26e4003c93f000f27f4003c81312f9000e1f180038016000e00080038006001e2d280078012001e34f80078ab6001e1ae80078a8e001e1f680079386001e42d800782f6001e28b80078d0a001e2e98007893a19ba001c555000727ec001c00500072804001c04b00072844001c00b0007004c001c00900070f8c001c001000727f4001c59d0007000c003c047000f0f04003c029000f00fc003c3ad000f0724003c1c1000f0d9c003c007001f247c007c2d3001f086c007c1f5001f009c007c217001f02f4007c98f001f0074245400387c6000e50580038b4a000e00080038016000e50a80038006003e274800f8bb6003e285800f8332003e478800f86fa003e44e800f8172003e00780119396215a007ca15001f240c007c04b001f2844007c00b001f004c007c009001f0f8c007c367001f270c007c73f001f204c007c809001f2adc007c857001f277c02d4003942a000e1f180038aaa000e4fd8003800a000e50080038096000e50880039416000e4fe80038b3a000e2d280038002000e00580038026000e00480038f96000e3e880038f8e000e50380039412000e0ab8003823e000e01380038ba6000e544800386e6000e33780038172000e0088003801e000e4df80039386000e19580039026000e404800390a6000e0b38002801f161c007c98f001f085c007c19b13fd000e50a80039422000e4df800386ce000e20480038706000e1da80038a22000e02480038e96000e4ff80038006003a008c00500232804008c04b00232844008c00b0023004c008c00900230f8c008c5a900231254008c3670023270c008c4090023214c43c400b800a002e500800b801600460c6801193f600464fb801189961a7a005c00b01190036004800d87c60036002800d940200364e1800d80aa0fb2005c00500172804005c04b00172844005c00b001b281c006c9fb001b0ddc006c9f7001b0bdc34f400b80160036002800d94020036008800d8b5200360068015801200561f1801593ee005600a801793fa005e3de80178056005e10f80179386005e4ff80179026005e0118017956e005e00d80178826005e07080178aba005e2698017898a224a00ac04b002b284400ac037002b27ec00ac69f002b136400ac04f002b03ec3d0400b8022002e002800b9402002e123800a80230034008c00500232804008c04b00232844008c00900230f8c008c25b00230964008c3170023120c008ca0b002326e4008c9bf0023204c008c98f00230054008c04300231f2c008c01f002327f4008c9fb002327fc008c0fb0023066c008c011002f179c00bc219002f0ebc1b04015940200565088015940e00564fb8015802a005e4fd801786ee005e17b869e802b27dc00ac4cb0d3d0036002800d80960036508800d80a62852005c00500170024005c3e30017012c005ca110017002c006c477001b204c4dc400b800a002e500800b8012002e1f1800b8f3e002e12d800b942a002e025800b9422002e23b800b937e002e49f800b93ee002e24a800b93fa002e28b800b800a002e1f1800b8012002e025800b9422002e23b800b93ee002e000800b9372002e05d800b838a002e091811a80130f8c004c00500132804004c001001324d4004c9450013250c004ca1100130024005c01300171204005c48300172854005c93f00171554005c9fb00170634005c01900170084005c9fd00170054005c25b001716a4005c00d0017087c005c0170017002c012c9ff004b23b4012c1ed004b25841d44015801200562aa801593f60056009801581f600560008015928a00560028015940200564fb8015801200561f18015926a005650880158902005650a80158906005649f80158ab6005602880158d3e00562aa801593f6005611c8015848e0056010801593fa00560098015803200564dd8015831a00565058015829a00563d08015807200561f3801590ae005636d8015896200560fa801593be00560cd801480430024010c00500432804010c3e300430004010c93500432844010c48100432854010c483004324fc010c945004327dc010c5170ab500660048019800a0066500801987c600660008019926a006650880198902006650a80198906006649f8019928a00664fb80198032008628b855a8033001400cca010033229c00cc001003324d400cc0090033284400cc4810033285400cc5550033161c00cc98f0033004c00cc9fb0033063400cc9ff003327f400cc21f0033096c008c9ff0023066c008c49f0023028438e400d80020036505800d802200364fe800d8d560036356800c80230014008ca01002316a4008c001002324d4008ca1100230024008ca0b00231204008c94300232514008c21f002312540084017800a005e50080178b52005e0008017926a005e50880178012005e00980178906005e1f18017843e005e24a80178ad6005e1af89ba801b) (ReplayFast.packedGroup 2 0x10007000c002c81b0b15000e4fc800193ee000600380018002000e4d78003800a000e50080038016000e00980038006002640480099026002612c80098b52002600680098ab600264be80098716104a000c00b0003004c000c00500032804000c5550003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12000000201000000110020010010002000010001000000001120000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12000000201000000110020010010002000010001000000001120000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12000000201000000110020010010002000010001000000001120000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 56, 60, 96, 112, 133, 148, 160, 173, 184, 188, 216, 225, 253, 256] 0x12000000201000000110020010010002000010001000000001120000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 66 ≠ false
    have hv : Q7.OrbitH7.ext p d 66 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)

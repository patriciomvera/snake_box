import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45d89d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x104147) (leaf 0xc758723e)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x10a131) (leaf 0x2023f470881)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6d66234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1a432825) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2844f88f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3344)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x15a2a452825)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1c61cc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xced96242)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14622c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x11318f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xb215c2a849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xea1b434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd259d338)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f2fc)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043c871) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f81f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x124818)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15623445883) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1d432863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd0d9a244)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109145) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x18628c41803) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234466851)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee15c1b817)) (.fork (leaf 0x110197) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1aa33462845)) (.fork (leaf 0x10615d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x2023846f8a1)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12589a)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x118a2f)) (.fork (leaf 0xc21642b849) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd45a1246)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11f80e)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xce19431823) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb7d68236)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4346)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5789f)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac3184b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122814)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb224a)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1b43582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcbd9031e)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x11718f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd9dac248)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xb215c2a819) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1a432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x123816)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f821) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea39462865)) (.fork (leaf 0xf61cc31853) (leaf 0x13b846))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc4581300)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822844f821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae1642b853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043c841) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x15629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101df)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb9d6c236)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc4f897) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd7da8248)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19431845) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744a81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c244)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e634c59873)) (.fork (leaf 0x10817b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12689c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15224444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcdd94242)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c15d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141852))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21842c857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5d64234)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219422825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd4da2342)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc658523e)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da334658c5)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa25449815) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x107147) (leaf 0xc758730c)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b819) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023f460881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11b806)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69853)) (.fork (leaf 0xea1b432845) (leaf 0x106605408))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3345686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10314b) (leaf 0xcf597242)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1ae1642b847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2344668c9)) (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcb58f240)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x11518f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181df)) (.fork (leaf 0xde1ac2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbc5712e0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd95ab248)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21642b855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd2d9e33a)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d234464889)) (.fork (leaf 0x10aa13) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1a62cc49883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc3d802fe)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb956b236)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1d432825) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124898)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129822))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb155b2b4)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xca18c22825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd159b244)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x640a813024043084)) (.fork (leaf 0x16625449883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61d439863) (leaf 0x125e44486))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be35c63897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12681c)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13224444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4207c0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc32835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcd593242)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ce324638c3)) (.fork (leaf 0x10815d) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xc21642b819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb5563234)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd4da2246)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11f88e)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb8569236)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda19422825) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ee1dc39837) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xda19431845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19416825)) (.fork (leaf 0x17a2844e895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x122894)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0xbe15c2781f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439853) (leaf 0x125643484))) (.fork (.fork (leaf 0x105145) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdcdb2362)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45689d)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0xd619c31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x121812)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x5702e)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846f8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbd5732e4)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10c151) (leaf 0x12581a)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1161bf)) (.fork (leaf 0x1b21642b855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb4561234)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca1b434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x123896)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea39452865)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4d82302)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c22844f821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x13a2540e815)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xc21742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba56d236)) (leaf 0x1da2f4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1161ef)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd85a9248)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21642b855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca19431825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xd1d9c336)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf61dc39853) (leaf 0x126645488))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10a17b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee17c2b817) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19224444809) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xce595242)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbf57723a)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1a433847) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21642b849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb6565234)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd55a3246)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da344668cb)) (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc6d8623e)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7a197c7ad0f660c62196c435086208ca195c20b14ad0ca650289c114650c9e4b2896704610c8635b8a50863f24fc4a18a6e863323e447e8234862b1aec52843138b86028c14a430d8e4e259c389430b94ae1e44583878a861304c40998232860f17140538294860b1604181c3e707ca08ba180c3e307c208ba17fc8a112350bf67868f1c85270a4c6ae42fb8526356a17cc2931ab10bde1498d5685eb0a4c6aa425b84b6319a179c25b18c90bc612d8c6285df096c63042ed84b6317a0c9c19318b10bae0c98c5685d3064c62a42e78326314a172c19318a1099e1338c3685c7099c61a42e184ce30ca16fc26718610b761338c2e85b7002c613428f851e2f4a16cc28f17a10b5e1478bce85ab0a3c5e641a7834e2eb2143c28717390b4e1438b9a85130a245c7426585122e3212ecb7f04ba09945b842d184ba2db2167ca4b0d1d0b36527864e859729341bf405b949a016a164ca530152119c09142c794ae152c2aa8a5f058b1c943c742bf94b6152c1bd83b685771e4c38e876a856f08e434088ab0ce90ace0938a52856335d46bb82a186fa296a149cd510002354a148c20714ad0a2e5298123007604a2141c08901050a065d28ba701331a3404c8a5c84cf30ac11d8c2c83273134627819183221ca40c98a5e8323064452b425f98722aa461d425b98b6090c62e4257982e30545f58aa117d9002e5ec800b04fa0a3c608825717862f4c5f2800b051e069c608825718262fe45fd8beb17da2f845e88291177d095e6018c01176a2a5c5db400b85260a841478bd504fa2f1c1458bb3050e2e8c141825b04be099c140825700163c6c78c8b328017002c5a0425784ae2d3a140c28116b1099e1338b6684bf097c5bb425b84b62e1a141c28317290a865ec8be885270a3c13e81a717fa2ffc5f58bed17b22f945e98bc505232eb45d28a8f174d097612e8b5b046e2d7212ec25d16bd0a3e5e4823d179509f60d3828b1761069e147829104fa099412e8b8117062dec5b78b7116d62d7c0d38b5c85230a245c8428f850e2e7a145c28b05120a0c5c9428b850e2e82144cb8900062e2a143cb9704722e62141c25b04fa2e1212dc25f04b62dd212fc26704be2d92133c28104ce2d5a140c28105063c6478b8b308507002c59f428184ae2d3213ec25b04ca2dca12dc25f04b62d8a12fc26704be2d52133c26704fa3c5c78a8b2e84fb002c59e426784ae2d2a132c25b04ba2d8212dc25f04b62d4a12fc25f04ca3c547898b2c84cb002c59d425f84ae2d2212ec25b16a2097412f8f111e1e2ca212fc00b166d097612b8b4484b7096c12e8f131e222caa12ec00b1671096e5a38257949a2d0a005ca49166900260048af30015094e0048af1001509460048aef0015093e0048aed001509360048ae30015001e0048acf001500160028a7f000d090e0028a7d000d08f60028a7b000d000e0028a79000d00060008a77000508ee0008a75000508e60008a73000508de0008a71000508d65278a4b14d508ce5268a4914d108c65258a4f14cd08be5248a4d14c908b651e800a844f28dc005421b9456002a10bca29001508464e8800a840b2564005420392ae002a100c955001507f643a800683f721cc00341f990de001a0fbc869000d07ce433800683e3219400341ef90c6001a0f6c83f000507ae397800683d31c4400141e58e12000a0f1c7070005076e352800683a71a8c00341d18d42001a0e5c671000507263378002838f19b400141c38cd6000a0e0c663000d06f633080068377197400341b98cb6001a0dac62d000506ce3158002835b18a400141a78c4e000a0d2c0070c4a00120d1c0070c4600120d0c0070c4200120cfc0070c3e00120cec0070c3a00120cdc0070c3600120ccc0030c3200020cbc0030c2e00020cac0030c2a00020c0c0030c2600020bec0030c2200020b3c0030c1e00020b1c0090c0e002a0b0c5fd0011057e2fd800882bb17d4004415b8be600220abc5f1001105562ec8008828f175c00441458baa00220a0c55d001104f62ad8008823f11ec004411b88f2002208cc477001104561cb800482270e54002411187260012084c3910009040e1c7800482030e3400240ff8716001207ec389000903de1c3800481eb0e1400240f186ae0002077c355000103a61a9800081cf0d3400440e18696002206ec3490011036e1a3800881b30d1400440d3834e0012067c1a3000903360d080048197067c00240c9833a0012063c19b000902fe0cc8004817b065c00240bb832a001205cc161000102de0af8000816b057400040b382b60002058c0bf000902be05e8004815b02ec002409b81720012042c0b70009020605a800480ff02cc002407d8162001203dc0af000901e6056800480ef01fc000407580fa0002038c07b000101be03b800080db01d4000406b80e20012034c06f0009019e036800480cb01ac002406380d20012030c0670009017e03280048087018c002403b80c2001201ac05f000900ce01a8000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9dc555827a8c6305dc06982788c5f387447f8e1e88db0d04236862d8dae0492315c92f0a0e245c43d82308c530e7c48b46279a6e0d0469a46259a0a33846744623920e29ba310ca51020e2a6c082461f904e1fba30ec8030fe115562aa8a5a8c370dec2784619831e13ba30bc0b501660a42107c20f14ad185647d88f714dd184e05485cf052916f6151829c89d718dc444434194b213ac1a0882b14ad13ae4178a5287df0fbc53141c182f614720ddc1bb0382221a226c44d11fe29721dec3bd14b50b6e2758a5e84fb155c2de4267846e18ba12fc8ab114e08c2096ca5305662a54096425b886610bc53641a79b8e0f4c6e4419392322c6c48a400b84be184c12d8193050e312c133800b17b2069c5f082db04ae2fd2005c2db04ae09f45fc8c0f001630a2309c60718e9097e6458c890c2631dc12f4613850e311c17582f305c7181c639428785c6184c16b8c0f050e09f45fd4613984a0b5c6058c011806308c60b8aa318290b5e1438bf717b20a2612e8bdc850f09740d38be284bb0b5c3098615050e0a24308825c8c2b0a045d54613882a2eea308ca5b0c2618445298b7b0c962de2309ca5716f601645bc461196f2015c5bd460f9a86001c6a2460d9b0600146c2460b9b220e7c6c946099c9a100c727459d9d62145c759438f871e3b742ce8eda871f0e3c53142d99dfa094c77f428f9e0a0024783427d834e2f9c147841504fa2f0a0d3c2d90c120a040d34609882a2efa140cba50502294404a8ba68c0f31a452c874318d51816048808d14ba24ac5284415976a02ac5db420b845608ca103c8ed082902f652b8207017a082a301c23d046517fe497863f10f222222fec37507360d622fdc6390ed917e6392878c8beb22c433f86748be7064405582948be329742f38b1d11a9179e4668a5c8bbb173c2ee85e58aba178605082328bbb061c2af45db9c3a387c21b890f14b9176653189ef163a27d22ebc07900fa09d22eac0b1013609d22c3c58714c5172e52988270db11726025834e8b8f108407e84268b7b0dec27345b394b6119c2d7c051076d16ae3a18a588b4f0914123822e8b4b29b419282a30535168e35c8a508b430a940b9827a8b2b169415482768b23063414a458589f213ec119449f893e127411745418a721504536457f94b6100c1e0456d912a227c11a456b94ba215c49388a9140e158a1cfca61073e296a2b2ca5d11a62c5446a4563919e29722b0c599090e16322afc2a50539157614a829b017e156e15382328a7f0c743f845318dfe1c04537452d9346267c4ce89a1046a1be437d8a6e8a533a4c4d28e948a4b0c6421185219216244411a451f94ba08d433d831911a9147613a8a8b04f1145e29f8a608a2b0e7c29744558f0e295a20dc4fb02ea1352204ca610a622b6429543af89e22abc275438d87b60eba02bc05714b50d4e2e2838c857333d415c8cf6838f19fc35941218f6e1ecc53740618f6a1eec537403d94ae296c1d48553072a0edc10380f7017a08ca01cc8c106a5009e52c873f0f921fc2012c0290056009411b8039007a018c0328a51004e0fac0e38a60804f00e452884090a1a294c0308025004e0acc090812c88130184012802714ae106c22a43eb87d6202c52c41c794ae29441c28a59125e202c0e384030751071e52c8919123621e40e38a5b04620e5439f84090fe5143652c880b0e7220ac3f9450b90f208c2283c8bf0a0d142677185d11dc9141e43c89168997296440584ca8a07230448b438f9db63b741c78a0d14b9137640587f08997296439c88270fe5130e42785ad07f912be556820c895b269c4d68a6e89530eec52d44a7994e32f2252ccf5055633da095c12b14a5128652c87390ff1126653084930a9611c2247c8d714b9120e0e181e5046111ee53084930a9a11c223cc73f08ef1c64389447594c214a4573852c858f154c16344718a522982234cec5049e3b1a22ec725046910de70e84371c3d116e7498e95136626d411a445594a6112e19c812c88930f6c2c2412794a62a4c093441f9bde381220ece59049a396a20bcee7082d106e53080250056019409083a914ad0fa656e8588876b121c2c143ad8fea29621d4ca5b0aa60eea090c03914a20ea41da8403075a02ac09083e907d7296439c835487d31a9c1f583e884a30944778441784a23bba20ac8b512350e661cc8a5c875b295c032802b004a10741d68a608817267c4ce8a6e881320bc52c440388d2296a1faca21143629ba1f7c58b158e16021f6ca5110161ad21f5cafb0dbd0fa635386dc83d71d9c0f58764877f297c4c88b2713290ed601c803d07090ebe2cc8584875b296c2a983bc87532a5452943a78b3e09242c343a5872a29821ccc40115a2100a1cbc7930e2a1db21caca570aa60caa1c9c7950f3229ba1c8ce9309fa3a521c7cedb0b5e3b721c6c2490b19094677582511dd90e2e43c88bf108e21121c4c7cb0f9208c21c1c8bd07050e1e528880b0d650e161ad8a58870722ec118437f8f0e2c243c4437d8eca2c243b1435794c609241ab42af99ea0abc67b436d831e1534109435b94a2202c1a243578b3616221aac8270fe50d4e45f8230869f296c1a68ad507750d361df8a5a869729b41a4c2510bb90d1e2c28a62868b294449786b2867f295c0c7854d05210cde31e87970ed90cd60c784e68667282c4f843318306) (ReplayFast.packedGroup 6 0x37ea169c2b10db23792158c2b10c4e373a158c2b10c1a36e2158c2b105a60b9c17a8d6685630ac46d242d38c0e0b4c3658d288c0f181c35f8d128c0f17ac35d8cfc8bd7169435c8ce68b4b169435b8cd28b4b174c35a8cbe8b272b1c2cb85930b49174e176860719510bb616e82ed19290a0e11c801306020a0a16ec2e505ba31fa2ceca59039e18722acc403129511e611d89630f9211e2239c81b04a624d44e08a15146511a641c8654870328c44a6434394621a6202ec34300b90da6239836881af11cc06b41d78ab2075a1b3c5d306cd0bf62f5838084bb0974377428184ba301c140859d18390b9612e82e505fa30221c7c469071d1846308838e8dcf11a437347258c221b9a390ce911d411c6e7478ea08e2f3a4474f47159d1e3a7a389ce6f1cfd1c467378e7c8e1f38f417d470d9c3638ba385ce191c5d1c2670d8e2c8e0f386471647059bde381a381cdc31bb11c066e28dd88dff37146ed46fd85e236ba149cd1d05251bee68f82928df333c468346f799e6342237accc919b9002e0058cb48de3002c65946ef980e0b9212ec6ef04ba2f7a377cbdb17e50a3e77a828e85e73bcc14742eb9dea3be2171cef31df10a1e1438c9c85a30a1c64d400b850e002c64f428985a23202143c6ef05c60bcc1758289050e3122377c2d1190d1ba61688c82851f3bdc14742519dd209421c7ced9071d1b9e76b838e8c8b3b5432246e19da61912234ceaf08d1184675684688c133aa430844159d4e105217dce4b05f50be672482f8883b391c20e86091ca5107620e8e5e8dbf382c36ecdf70db7378436ccdcb0c4f36d4306c2b11b410bc66b882f085df35b417742e99ad20ba2305cd6505cd0ac617a860b0c1a358c1588d788c1b18346c3460b8c163652149cd3105250b7e69682de85ab34ac16a460f9a4e0b4a17ac6cb05ea183c69286271a71183e3078d468d97343c35fccf90d77338c35ccccf0d6f32ec35acca50c0f3244176c2dd18f50b9660d828085bb167430382ed05ca30f460c82dc8c0f181c636459d980a0bf65ed8bee84cb2dac13242d996d20992147c2fd051e0b64781428f851e3c2a17ec2fd0b3a0b64780459d851e3c22234c4691d86167475c446988d23b32308c6111d82167475b461188d23b2a20ac4151d7e167475a441588d23b2217dc2fb0c12395a17dc41d1cc50be617c86091ca90be620e8e6085ef0bdc3048e5085ef107472e42f185e20bdc1588d8085ef18346c742f18c163672177c2ef05e20ac46bf42f18c1a3632177c60b1b350ba617482ef056235f2177c60d1b150ba63058d9885cf0b9c17482b11af50ba63068d8885cf182c6cb429385260b9c3138d4085cf183c6a742df85f60b7c3138d3e85bf183c6a642d585f20b543138d3c85ab183c6a542d385ee0b4c3138d3a85a7183c6a442d185a20bc41448c4305d10b463038c7085030a0417782e705be30fa140c60718dd099616a841505020b4c13282d10c211ac675d85551d791a0e1a087f4860b298c2e0830482cb08ec0e2818902c9188e70e8e1f0bb6188a33ac2390d0619d22fcca570f2617e2041c239010e020a357ca59104e1fba30dca5f0b82186a2fec0010bf917ee3cb85fa8d5b08e406180a3010517d63f78a588abf08e42fa438d871a298a23bc23b08ed14c60c1855e8a5b26744cf85310a59071e0e38a50871700041c5430d84760c3218ac7bf056d06a62158a950849061652886b515fe0c520bac24309f6061410a81750351049e093812a8d571fcc52c40c1847a03022c4c58914c516062c08a628b17162c53144e789ce297a354c78d14ad1a9e3c78a5687fb0ff452e46a580022112351c24f13ad1a864cc8a5e8d3f264c52f469d931e297a34dc99714bd17de12985f68217042c52846938d662942347c6b514a11a363fa8a588d0b1fc452c467b91aa297233cc8d114b90d6600083588cef234c52e447d847605921fdc3fb14b90ffe1ff8a5c8803100452e4405880a2972126c24d08f919ce11c8082820b0414528410f821e2942083c10714a104360868a50806f08dc01b420d841a295a274c4e914bd13c62788a5e89df13bc52f44ed89da297a104c20914ad01ce00180728a5714ac530452f8a5e29821a8c23b0e25001e003835087730ee452d45338a662982338c25314650f061e08a5a8cdf0edc52d4009801228fa336c9ef14c519ae3fb8a588cd327dc531466793e6298a332c9f114c504960928a528247048c52945838b06298a331c2390ce918063f98a588a031fbc52c44ff80121802170c4ff0a0229b216bc79913721da2144c2e105ae307c6108c17182a095c33182d7183e095c60a8c1718421bac6018c0717e22f64144466394a204e46008c0717e22f6414442d785ae198c33282d717b20a245f98bdb05aa105414082d304ca18441688b6915062daa332c2d717da2fc45ec82888cc72fac5f88bd90511198652c87f1161a1fd232fca591016009a32ec427065a10cc2178225045229b232dc39b073a08ba32cca5f0b9e297c0c7827c8caf295c0e2818905210fb6528863f07d9194e48a8b1912351946650879b1945193e245822e86db01ac02f836c825304a4529464d94ae1e4c16243bb94b60edc1dd836f00d208ca308c61116f90e3e1c78ee08c8b0e3c76f42d785ae3032140c2811751105620a8bb88c8302a419c82948c67))) (q (ReplayFast.packedGroup 6 0xcb2482c0a90529240e059816492030ce414848f98cc2059452b48e98afe194a04bca590de2025c0498a51068a18fa1adca510c7e0d6a46eca2311b9239e4ad8a2313f1237644d8a5e91af02a409248d5875a19841a0832a91a70acc03d81228707288c1c189f88a6b14dc29a48d188ce02a421048cf84e6032c13b48cd826a04dc53648c9822a08ca3d6c8270f590ed653185990769016602c8a5a9187095c172883d180122f61a0829c87f7297445e83fa90ff2974049887f0b5a22f656d83fc9177167c1fe484f9262100c48f47e39c521c4471c871505f21c9444f82511cf2212474584171d361824370470f848608d2358c6b10fc51846358861088a7114c38742f7909e114c17b44158d62105220ec45308391ba63fa86e88c171fcc30542e98fe60ba2177c7f305dd1bf63f986fc85a31fd416842898fea0a22143c7f5050d0b4e13287f30fea0b4c70645a58fea09942d245eb8fea09942f542e784ca1fcc3fa82e6856309943fa87f30562378a16ec2650fea0b72303c7f504ca181a2e9c7f504ca174a176c7f504ca0bb2172c7f504ca0b9212bc7f504ca095a37ac00b0de91b2e3fa87f304ca1b2a392c6b10e490e3e358838e8dcf1ac437346098d621822389c84f0e251c46427871085f3114c17c42fb88a638fc17d48af909e39aa44fc84f1cd90d8e42c836314b9226e0c6847c912f08cc2c2836109a5187e30f8a589117063c14e488394ba08c4445884b0ac518e62528d028bf717ec31c879711052256201894514b60dec210489394a6119c09482b3014a014411748918cf22c4c33b488b915e22c411848858eda220e5828766910329842a981cd08e120e64958838888710ec2218a6c90ff297404985ad07f521de60b86eb18290a0652e8df5086e0a0243ac5cf031e0a5a439c2650fea0bb425385d30ca2323a438c093012a158a437c87b10db249c48b427b811a0a9c13d46438b5a190a435cdb31bae21a66dd88679b3e369a431c84f08a639c46d98da91b76375c6f58e011c2a38a471c82f91cda39e44318e751cd6107471a8e251c2237f46f388659ba6367c35b48638d623a3441587210dce182442ac2510dc2105c4244847880619ba378c80b01262942005c7f50de221546468853108e002a42ac2d10015214e10e8c76909f2984732848d1ccd1fd661c817b18751ac63588a608fe71fcc3fa8a5c88a7390c7208453127a2942424cefb051d211e14482868fa31f4452e48458c921e0a421ca5f06f621062a584e684fb09f452f481d9262245a3d4c81d0f5208ca41fc403128a10aa1b9c373086206a241ecc17027230520fbc1f70d3520ee028803f807e00da41cc68b0ac520de1bb835886ff0dfc52b41f783ee1a722c7c58f0b1914ae29e852a82a7054c4484835879208ca15dc7930e3a0aec57c876c9067022435648318a6e29b2417c793046920ae74d8e9d07223a04743464381262022115cca10456328a16cc651191e1832140cdfd04bb3844712425784ba095c140426585b2190c13248259b4e36ea3d8cca10f62328a40eca5d011e10d41cc421d99420874651481b9c3a111c70f48198b9e0dec2108ae108590b6e52f82db15aa13ba40bce751d0d0d9652e885914920d9215ec08d057a18ca40ac2a1085520260bc8272900f166c2c645219c3a148470f47fd82f2135a3fcc48f03a6158a3fbc09d01811fd66af83631ac1114e72084531c851fce6af88591ac11f8627b87e08fe3215c4bc415395f2223a0a6cc17182a05340a982328fdf0d4411847ed9c2a38a23f5c54b0a651fa642786a48fcf39e47458e9a889b113411947e38e4a182412886e105c6105c17947e189ea29b23efccd519d11f7634086628fab18dc11847d38cfa198a3e8c319046a214433d47c794c214f420447c58c7e26fc44445358a8e14d23d5c80b0f551eee2e7818f0c811ede40184a08f6b0a64556829a84cf08c43c582668f671d3c10747ad90061eae39c87fa8f5329741b0843108091e963e587870f060e223d0ca630b8a0fba3cdc7490a011e562808b0b0d191e4631a82668f1f203c346478d854a060c14f478b8e8e1d141184789836e08ba261c4c314b91e1e3a0873f04611e0e31b82668efb0a9c050829888ef1cfc23b477b94ba215c394477994a21a1c37183208ee725744af82308ec72134352475d8b8a1744336421f843e08941964759845e169c0b247558b56137204bc09701330264528475386821a3214fc29d15320a7a257ca57095e0caa327c4890c9d1d3e191833b14d91d3641187ff0d550de61bc8358874f0e9c531474b84c60984117474386be0d6239ec3410a011cde41187fd0d191cd610a821906591cce0c4847c8e63085410c8232875f0ebc52f445388a624e452e472f81262972396c96112c608c2395ce291c5610dc7088df31bf91ca652e89270ac51bbe52c8739100619aa2dcca590e8e1402194ca5f09ee16e42784253925a094c40d83288dbf297c2e7818d09cd1b767398e888db739cc74242f79cd2391417b46d99c4238ca365c2d31c251afe6fc8e128d7737e470646b99b9a378a35bcda31b6d183e6d18dbc8c17183c30546b599f6344234cccfb1a2d16962d28ce48cab3344672462799a233aa2e9c5d31979187663e8c9885bb0b74649460d98fa324a17ac2e70dbe388a173c2d30dba383a169c2d30db6) (q (ReplayFast.packedGroup 6 0x104e0b28a56880f048c54d8124880b24c44938400853b15542a58a5f14461a82075c2a10351025e04b898d006a15a42bb85710afa15ec14e8a5102e203aa07cc40314b60eb433083410d8a258a075ca5914b611f420288dd01f2201440980eb04f1101623e819114b2202c44d893914be1a7c52982a10352217c1c4866102ca295a14ec09714a229642bb85710afa071405b851b0a4e148c52b89050996202c30088bd14a503e64f3841281d70a14064c42715a6109204bc171012e03e4064898d006a08ec01c8a590ad215dc2b8857d0af603ac0e280b70a4616ac52b8949080a279c1c4829d085625d452d44058d0a262c47c8859124e21c2075c23b14b211f444d819114be059452b894901d614721c1c39f10c10a7614e88790fd1025e07c80c9131a00d42b485770ae215f42bd8171012d03ae142842711ba0e0c34f88150711025e52c823b007209340758653124e141c48b8389073e27e43ca8097080a146c2d584d10d0a215c203440594b623744818404880f21c447c440588560dbc119424d94ba101454683fe81f308ec4c680390806194a075c549129211f40e28a56819308ec4c68039006a177c2f185690aee15c42be857b13c2264406484030ca5032652c80c910b208ec01c824d141605c452c88c70126245c13988f9073e296c29f86610d1a03ac2d58341080e255c43080f8849b282c0b8851d13fa280c3ca8341049a05c40b2424d94ae198439c861f105220844b08a53012a025c15482a3124e246c2f88a5b040229bc12788cd14da263c12680e30252141c0558675046126462be85690af615c42bb8a59006a26344f080c91416281c0b8851d13b208ec01c84d109a6146c28c851301a6194c23e81910f2a226c34f890304660a8408988e8931f04041e5823281f30d8411940c9847600e452e8653080603e4546893107fe245c52d839f01d6296c52c83610f2a200c4a483410d0a295c2d5855310c2032411940f994ba024c20040eb94b21e541a0817112c224e4139866114a603ac07c8a5700aa0aca40ac85f1029137652c878709b926360c0816714b215f42b4898d02ce00d411d85690af627b44c78991012621bc43d897b080126464378a5c931f18ac528498d8f0e1a144c588a910dd103e0c08167081e29624c5c80b14a2297437889609303119c52d497d80aa0ea24bdc931122d25d6150837b121b297c3508b070d3d03660548426806b296401a8a5d11520364486886f0711243601a897502e2036401a8a5d115208ec52c85690aee15c42be865310de249c1188917073e1e541a0897b1206071405b85ab14ae1a144a48295121a23e24bdc16514ae19844a4809711f208cc04a8103022a15ac269497594ba22a45288a59047618ac33f835a92e729640e28a57101619824b1ca53129b295c49ec86112992436055867492070d0452d840314b211f44308949104e147452982850266258a430ca5b14ae01342a984a900d60e52310c04b024d0266402868b0d25025604a80988827198420945499292104e4818a56881f200c3c38684874715fc48d43a18f82282c4fc42fd8006110411940d990f200d452e88a9124e245a04bc169054a1472033c2a111a100ee0018234806b00d4291809714b2177c2f185690aee15c42be803b00ce252452b855314b5019e033801d003608ec52c80b304e609d440780dd016a295c33087cb13da18ac3298a51050a1ce449c860114a60c24073846c80cf019c06c8795068216f2033ca5b0a8e096a01dca590076019a165c85f0d49039e0258a5a816b152412d4067865a2964486847d01961e541a0829e80771f044ab832c806b039c04b85df0bc615a42bb85710afa15ec05a852701920cb405a839f0476296401a8a59101624ec4a7403594a200d4099803b00ce294c257873912c20d5201ac0b514a20324207832d08620e7c11d8a5912c224ec48a8171080600d449c80a914a500d6210823b14b229444b0893b08220a84528839f14b2245c498892707f60d8c01a8a5b076221841a088270cad00d61cf8917126224541508a51002e003c52c8a530826010c01a80490096188452b83a1101e1ce41d1860105fa24f40c682ca8827294c52c812508da0ce43ca8a570f821ce42094961900605c447c486194b21e543e589eb0f821a943c384138c0205c447c440f865a0e7c45a840f0826253c5288917122a296c498894514a6012c1dc8065079e1884188825a8ec725843b1429d90be218214cc29d15260a624b1c04b08d9256652b820d150a083a064c0c912af05a423e80bf04e9032652c87c102fe11f4064893d0f2925560b68951862e09ca4a7c92f122d253602a803c929705c4268476390f21d8a430c86109cd24162d5852e816b2964482852f038a02d452b8749129209cc40789390c0222f4529494994b21f044018660920b02dc29748f9863a09ca45ec3411209039e04b8a590bbe178c2b485770ae215f428d85190a2623e445e80d901ce1e5245ec53704b5039e49e80e7117924f61a0820f104e241452940d98f8216f415180d904ed23e611d8a59016624f452c88030f8202cc47c493d84ea09cc05f880f01ba24e449d825b027a194c201832d14a612a40258a5a927729644f680390e821a1249cca5902ca295c499c73906a924b6498892707f92496118832710be21e4352490d82fe) (ReplayFast.packedGroup 6 0x1ffc4068a6e948b001411a47ad8f821eb2420ca5f1082152c06384f09487152c2794a418712239a1a4c349135f02344d748419082297a51fca5f0322210251ec191053128ee15482a314d928e6152818705310ef652d83c1150e0ef251bc19106a128d66e3856d1b9128ce52d85570ef3015433745a394a2168c57a8778913f348c18e8d20850f227c1438a31192d0a1e1438cae946332846518c8f15823232517cddf1bba0f7c4568a5c945b3a4c01d8e9494571a2c349880514b106f60de82348de7296c1b7842b02220d32376c6ed0de608d206ec27301ba09d21e4c3c914b5125e1228497113528a6049831704e628965618270943315542a5869a942b249c498840502060ff219aca5f0b860cd23f5c4930fd520ee0df883a9427104c1414a0d8cfe198a274c2330ab60244040c0811396269c060427d94be09f42ab837b15ca13a2397c25f0e5d27d61ed89a10e5e29724f9c84b04be1a924e4c80f132f3894713862f1c121aea02cc7930e3e1daa02bc05900ae294a4c9c09304e51b8e1ef88a914b9168e52886870dc6168a110c22104520cb2457c8b5128a24522c1ca630b36160a37bc6f719c233b23d9c3df0ca5074634781d10d251c4e6e3889d1b9102d62a880b48e23295c219842f0e6a1eca229c4530e250bee17d871285d30bec38842d585aa0ba2168c2d1195d227e1438cb08e27227c389441d913e39ea178c41d1c4238da177c2ef0fe60bc46d8481f85de36b23d3c2ef1b55107620e88ae85f338ec17c47a3886e297429087a70f46188a18ec31d103e29421dbca5b14be265c4c989c905420eda01ec86100791fde01087f69277294409984130219211632d822f0c9e1d0a0ffc1ff12751cee39d88449077031441d44c39096130a3dbc7b714b11cde39b8a588e9b1d3452c49f194c6281c4ad89f08c33297c2e186188507003414144958736125201fc04f007d1d8e45f87628077144401d49ef89120f641af85fc9123224452e47958f2a2962167c095059d1876374861c93c724ac48d49df94a6027409449d7944619a24eaca0b0ccd274e3e08664939f014c3374495892a20da4e6ce3905f10bfe49582fe8f8b215c3e241af88a61c4201fc0c5035e00fa4ddc52914bd26ce1e6816114d9192e184810a80b301643258a56934f01e403e8276932b3894407c8af1c6a10722bac021003218041a0809d0ab90d2604d89b280f7245c30289b300f509be01080190ab602743da4159924e18a20a5cca100c2328a070c9a7134215bc2b385790aea265448b839f14b62734137826902ba273c53085e314b2203c03d873914ae154c48284b50a6e0d244dd80e114da052c0ac888280f701ec4dd49d1827e1bac52949cf80fe269c4e6826904de15bc2b3857914b226cc39c87b514ad27362b38579139615e42b389a70ade29644e6826d011a01e4528880b13321ce43da8a56939b02044dd49cb813602c413b4081810202b413b49c394a20c8457a85a2905f1e5c417498d931a11b24cac927132926ee01080190ab6028406049b394b202c403f89b280f72964056807b136709dc4078998935f008400f80190ab61fda4d6c021003e305c60a814d027e294443b8a529353268448b892b1329269e2b385790bae008400c856f0ab609e428e8a51103e29644cc87390f6a295a4d2ca110ce10f461c8845b14bd05866e383d11b91057e0b0815f02510f366e48dc7079a296a1e8c3d114b51b6636c82f6934322b44d049a3832626861ed8a5c933318041a0829a932b0f6c52e4991929e142e43d850a931b015452b498b82221754119458394c6160c56f858892eb0444119497384e6021413c496399d233fa461ca5117da230a3f3c609113e1f9a3f1c41f1bd61c1c70084531c2a1f8a41cc041043207d215cca0b10710abe15c82af14d91fde18487f68ab70a942ad49618b3e1632277c4e701fe13ba459c8b3116e08c24abca5907121402170c135026e0b84184493b816e00bc0ea48318a7620c249cc927115221bc283823091df0f6c2e2856091d722d44a2865291bb296c1de8ad309511d0e1ba83d90e8521b6454886c918f12541bc488394a224bc31f868e90bf22a4397c92b122d1a8618e835586aa29622f9c51b0a260caa2bbc09506b6249c397454980ca01a408243838706246a27ec0a50ce5104e06180c5045d00ee27e850f14be08cc4d9803a843738a474d8e391d160be4108c89f1cf1025e05480c8806b05c42a488830af615c42bb856914b200d4350885f012e15f446e8653080608ec52c8795068208b420989610ffe2034463809514ba21bc11886630156109c49f88ef11d627e414a821b031a17cc53782110d39104e330841292070dbc21548dd847629644548a5d1276231e37889608a931a840b88548910715ec2b480350d422164283485f93da204c42cc9270e5e1012409c507122e21ec1c447e9812615aa350c23b14b215dc2be8a510d421f2c4f6862a8d4305c452c8a51101619840b28a568707245c201838281f3297c2a684e6812f025c07c809702e2152207cca5914a227ac4b989e9129e194c1cf880b14a224bc07c868f0c7d15264f589e913ba00d42b485770ae215f42bd84130a922964329866108062584049809514ba224433180ab11be109a2a4c23b14b219844b08093012a2974493886f1105109604980950e51)))) (q (q (ReplayFast.packedGroup 6 0xdbc2f042d59a2a0b52464c42b14ee232234dce150e1a1cac0d789cd0e2a08447458e9b0c12215202dc05700b516d62da81470855181e303860a88bb117434d4af58a1e14441194af3868222f456180a9052d24766ff8e11132e2474712488f84c2223a44fc89f045d101e05484069297166c4a54af1904e187c587860095df367c1584aed8d6e1ae2574c84b05952b9e2038a5293a7298c50589d285cf0e4c185400990520022132c26505ce382431786d895cb1e342f2447d82e211f20fbc1f7105d287e50f8a6e95c7092c3424ad7991a295c16e8ad695c30c64343856495bb070c1184adb903608cc451ce1d0882387a3f5c8a30fd52b5e253865090cb36cc6d48dbb10c90bf670e8e1f10360bf42904ad588160a7224bc16d092d0b0667a82c119ed2b4e11e8234958f05e4284458f8b6e163a532c025158d28be70e843d1c3d26c64d589b114dd1a4e31a8692942f1b64132891d886e37ca44fc3030bf9223652f8e811d0e2992370c6e1082d212649588a10fe51fd62d88a1709a11fce4a2891c8a1316c450384d085ef0c7434242f58a122122132ca2f17b2223444f82f70fe609943fa82f51c65218e2848a2f10c521ce4468bd910e51ac628486b08d7328bc35c4705945e1c1220fca2f083d0b4e5178bd9111a227c16945a597b222342d245eb97b222342f542e7945e22345ec889f05cd0b765ec82dc8c0f2f64446860684af2f6412b44a7911a129a37ac88d0de9002e446800b1992337a365ca2f111a2f6444f86ca84a3142412844178a12105a568ca2f1bcd2b3e4468cc4959b22346604acb945e37aa564c5b10b361992563c045006d2b1604e812482df05bc23e4ac182f2166c26849df864a04ec4ef417f82fe11f2158c88d145e2f646d982b090ab14243738854957b063445e4ab994c60fbc12a8302956b0cb452e45d3911a2f6416e84a710a6174a34cc69905a928265318a0913a52aae201894508452a660b887b895230454069823292eb02bc034897493ab119427f497d90ae2a82461ca6311522752453c1790f710b0e6778624844325f452d421f843e088412d42c185860b04119488f82de1cca446ccb7049632e231ccce119da18e226ac4d9155613523c4c55b0c651dc67128a9083ef1dc43ba81f683df0844745419f8f12298a03dc1ef033e01ec5314789890e1c0653185c50719067e0f7819f00f619a2172c1bf0f1107ce35a860a83e3031c069829e833f2f644f68ecf117e07c46e481f31c3e092c65b81ef1dca068c0cf8a5f08b63a046cf8a591a161f041c48ccd19c2223c43d84a50dea230c37c86e905260a1c37e8cc519b233b46818d1905be1e9c38086371d4a22346d989bf1b7e38c473882e483f710a454c842a83e307c40fd890c90b70dd433747e3999a129466a89628f8705e43e141fd890e166c3fe41f383e607f448647c3862e09ea172cdd505c90bb65ec8a53180620f417642e58dc622d44548ddd1c1237d43f1416582e205920fccbd905ca230a0f7c1ef03f2243203dc07b14c1039e493825f122d01ee03d885b121a07f455a80e68bcf1e9c6df40e794ba001452c8b0f0f861ef43df8aa10bce249c45388a11342097c345878b10f629441aa8601123217145298341117a100c05484070536109c05f80b101ce08ca55ac4870b8a29643e087c30719162e2cc8487076a2b2c2c54aa991720ed23f3c9cd0fcd1ff629e87fc871705e4514407b90b624340fd81fd14c217142cd824b090e2aa41d3838b049623bc52c83a713da0f6c2e2859b0712204c11b8747111e21ec437893114a201ec43f8093006a0d7c11786ad14a61cea554ca5d154222a44d0834690b72aa41258a5f10ba171452d885b03e60a845308ab5074e2a844d0859b090e0d1a1d3c5c507b6167c1a38aeb074d2ad652c824b071227b43a382370b8a166c550887b11de0f6c4f7865300f600d4201822f1567029c2104aa994be296c42e885b03e60a845544aaf925e2942554c5c514b22c3c3df878b06aa294c46883db13422a82553c7bd0f7e08c233cc4870b05179e52e85e7163619e2551c17704e90b96172825710ee300a447c63510f624bc4474aa194ba249c2474a9f9016180239dc87b0e75270e098813f13851c3e220890b0e1d2a761bd85cf11a12a6e52c88050cc12a5e52c87c10cc12a560548a8e95270b5467f8d1487b30f641174a91901e39d2547c42115b6108a546c281101d2a1e1968373084e027c11942b98572297216ac89f05a9182e44f860a85bf227c16f46fb913e1bea149c89f05250ac644f82b0950b297450585628e1f1c3c11944e794be0dec30d80c709cd2a0e181834687bf0f7c4568a5c9503100c41f8a7712e929fe52c87450d5d29f6530847f14f714f42974a79831e13ca038c07100ee108253bc42b00fe108253aca51126e18fc3494a738aa611d2538cdc110d50cce53188a9066529ae53188b50cd9020e12c83e7014a020a534c17709f6135a424cdfd1c2e1c340d787150e4a094442484170dc2182474d8e8b04222734714872b14cf18bc70447b98b5a09ca246c48d14c11e4632487908bef32843dc8ca28b2f165c2fb4a659d2e3a642948e710db529567498e95136a28b20d3cdc71b92069c41a47eb940e239a24cca610fd62adc24c4a4d8eda292e57c876a9493067c0d187d0947f0c3451f8350948f) (q (ReplayFast.packedGroup 6 0xb6456645e1804617825cac2490b3605945414b498492014c2e9859b02ca2a0e2e28a828ba7121c2e94a17880600f22e9ca1716161cfc2e98a51125624e431f81c6968b294c05e8b448ba7174c5298339169109560bb851d01a6135a0c5c1c504aa062c23e43c381ea04041e14b9381ea04041dc4b8d854a2e325c5c0f502020ef250bc5d314a60ce44548a171693294c02a899e94e32e2c3374a1794a2202c49588130d0926f62098620933f294c23384068ba7174c078857b115205641f3874c921f16ac238474d8aa622045c784708ba719645c9857d0ae222a40ac85d3161616ac39c892711d6194c40984030ea621845cc45d39152267c5c9857d0ae23a94454836311d6174c4938e711026281c266853f0d0a109440184448ba738243a684a519c2342c4548e311b3e249c43786531026100c6d9873d0d0a1abc28085311016200c4068c8f0dae1b145f68ccd1802305c0fc86f505ba174c37486f90caa0a1c64b82eb03e6336456686390fc62cdc16a87a71b4e2d246df8a7115e21bfc3828e150e1a1cac0d789cd042226f44a38941080622a41b181cd0362071463b8a1713fa286c4fc8327047208bc42280e91542243c41f4a1799c2174c32a81f30d6e38245378b130d7224744078e751d1a20ac3908609071e09445838415172a38246708e870dba3a0450b818f06f608ac0f88a42937b0e0c5cb499f94a2202c49588130d0926764ce899f123625044a3840b148e26f25ccc531172f17942f0c1030bc12e5674b8ac5958a3a4a5c9c59b06a52e4645489270ca6204c4a08947148e1a125c7c1c5045d26f64de8670971b05dc28e498f854a263a5c5c0e9045e073401e4b898a7614dc2638a3b0a392e1e3e088030d092e163338b270cc92e0e4028684970333fc16f4b5b83a2116a372c7a716b518ee528863b0dca1a3a5bfc14304652dde0fc8b7689b738446d484da8d27294449b86928aab155453042ed94a22fb41764b7d9baa1c1250bc2d3142d2dee53184810b820d1a5bcc85715812dde30e8b3496eb215c4444b73890e1f1a349c69304bd2dc60d3823d14691a6e6dd87050d350af60d382bd13651a6e599869a89b736ec57e428f8a7a05e42d684da84a309441474b6f90961ca25b6c09f02552dae2e283030b192da671282f88c8b295c413864496cf207c6df4b559c4e0be2301c60314692b464938b548d5b098c356449f893e227a3f7c78b0fdd254e3438ad088d311a44a94497836e125a5b2c59f16c70f6c1a94b6185ee09ca5afc56d110d2d266d48d9f169103662e280d8969b294c0618b4c85e72d041db42e385c60bca559ca590f822014330479f8b8a2aca182c5c115720c123cec79d0f3e29ba5aec2570c192d6e6df8b599baa2b3a5abc59f012609da5aac8130fd52d4e041889e96a319fc4c849c98d7e27225a7c3db04b6109a5a6c0a502551a6e578869a9673333466a862716712d2e70b8e289693183c0ab8db30d6d2c0666685eb094a07ca565c92715422c0433d4a13804202742ae431386720c4a4f9c013002a284a37dc879033227ca177c6fb05dd0a4e14982ee8dfb1bec37e42eb85261bf2128c25105d50b8e12882e28e0b2b2c3824af19596380a567cacb1c010b461688ace850f0a1c56742df9a360b7a566ccad1599290645a8a40950325145404a2b94562942344c68914b9242e4858a5c889311245314a9195e22962349c69314a1162e2c58a62874f0e9c5314a49834a29223c8c7470f211fde00f87f68f9b092c3e641ab892206aa041c0c30105247648e82808c1702c454845a58b4a182a5a3c1af10c5188652981330c411bb604386ac829b305c60a86ed029926c604388f88c6b26c474a409994a224dc04c8635154d2d1618482b2968702440604b41902220042054b25964a3a4a562c9ab1d29289e52989d1158900265138008967f0d042804b3d99fe1a624efc9df14a5026604c8a509677171457248098b362022568c8fd0cf51ad625386268b4b169425286b48c8b192422a44178c12105a12ec25d05f1055e6e98ad0828b055c0a28a6c882f0e3c20a82510c8a0bac20b828e91b3119c46c490b90a2242c55046898d12244444846038486069a2d4c5a90c15144604484fc8a1f3a4c74a845b0a22143c30146ed800a1bb2447c6cd0629101e2038a52835706ac44742af879a182c15786b4936b107474542cd80ae0b322d4cb170d6900ee4da803a8a8705e42a185a909a12ce62528cfe888b15f42b48272887b387470f843d088a29b22dec3230b792cde68c82de8e1f111c3874b3599562b3246cc3e711b111262cf844895670f9c5594b339ba22b42598c55b04662cbe0468270965b0a241438acf19b618e212cc25504b208ba595c323000d01f603e80b101912ca6201891e95f337f470848659ce221ac5658e011c12385438681af1d02297c432886315a2387470f881b15f2244452a48d9814a10820edc1db11b12c9657a8e94843737543838acb035e380438a8e1504352a9613a8aa504ed2c8e2538cd6964302843da4b1d8f6a171c2ad4b17894e195258ac32d0bc12c4e6e38dc90e2622645374b099c3a387c40d870e960f191420b48c99b5236ea0f8c1f111911c3e488870e960b19540f94aff9c222bf66e88ad11bf91ac64328ad08437086c3584af99c12380c34d4af79c2226522f0c42b084e) (ReplayFast.packedGroup 6 0x166c24386af0f2a0d04493865912b62e5444581cd00a622b40708a1712350e8e1a584870aa60e8c4ad8533096e18621a5c9bf0d0a202c528834b154d11de405868486db0a843374037818a00da1a5c48706da11dc342831d10161ffc5288857124e19641a588a9084a2674222817b12f111de2a984568697166c124873d090e2edc3ca86af0696222c5ca88ab01c207340298463942e194a22bc4750492166c24381cd038a2daa1d1c48716910db6503859b090e01841b686af049214041a08bb7124e22741a588ab1506222c0b48653039a038450b436d940e121c5a4434b8682154c5d28477150606440e6898e866b092c26e4313883e1c1a0c4c183046505a62e2824915d60134029816906ea0dbc59d855b155a1ed43be80a704661d6444f416980a601343298403122e171412485df15d6178c2a9879f0746227c0e281890e6614542de877d02d204f41198a810222044c1e2856714760d2a114c55b079628ea109c339049201542a98a5f066a0ddc1b8818f0626115c5c7855b04260db4114834f08c628ea487c1b10e62084a47dc83b045d22764508ba28e331c642854319901a0c623e2c80b1362294234dc8a1141e23ec4be46258672195a237c5bf08de13fa1b2c28905b22cd40fc8365192d128e2658c8e87870c745d943698f2e1da214bca470ed9048647d812080cb24dc3e2406180ca298c030839f1152249c48b421795ce028c32d406180ca154c030848d042e294c02a84670786298c4548a5308ce01544938aa701520ce452881251016220c4098b5f0eba060c15282968667298c3e0833286cb323c2658bec842f01945318061091a22a44e98e31094a33847678d9f0ca623ac4938ea5128e250470488131b6617643328217140e280c738814b08fe128c7408e9304f7333437a86f91a161e541758823104e1b5c5898c8f18021c0c168825719b21ba46768c971a062e2459b87e30f4e0b546df8da71baa1a6a120c55b04e901860328a63115201845298aa700aa119c054833914a204944958917102624ac40580550eaa1a143308879007a1e1c33f89c2847f298c3e08a0b170902062ad8081046501860328a631152194c436892710f2204c5dc806514c622a432c892710262e145058ccd0dea154c4f88a7b18ee0a241438cd90dee2edc5018653128e25044fe814b0b6236cc4758e09172e3a944378d9f094a3b3c030804d00aa014c600825705b2335467786250dfa342c3ca8b3719c20d0441188270f4e1f8c5378b13191e36fc16a87030c1a3754253865503e608fc4dc8e71124e38c41b180e906be0e8c6f9889d110e107c567863d1c2a2c243868b46847f08bc2d38239171a2dfc2f240618aa6019453188a90cb2249c4098a7b170a27f45018a0b0b6221b443c86531282251c5cb8403175209ec58585ab0e72241448787870ea617cc05e8383007a14dc26380610ab6023413883110f2a08fc36682410cc60da4465836484f7298c45486530aa619644938813170a282c2d8840310de1cf429f827b048e2b0c5c786af0a5e29c42638b2e84f709ec11c80a7010e24e419382730eba05ec51b829484f71cf42a98b8f0a5e131c13d803d0c3d2ee6528835b07da19fc362878712692dfe193875c96bf294c5138b7e94f3173c53c41eb83d62d7a17ace8105e92ede122816494f30dec53c4b9d845e169c0b2497f973a1c644bf8978976b202c342493590161fea47bc2a7007905462ad8151147519c628e8275012a29d2111c22304650c6649a8670824323dc18c863d02411dde5cf87770ecd2bfe4078aff1c492ece51288f897630a9c13a4671940619c2275c87b09d52ebe5368a3b062209da5d6c80b0d552eae01a865a975303a43374ba780fa08ca5d2c50b0326039c36987828fbb015419c833e88db1f743ca80ab08d929ee0d88a7a974725143294ba18b5611d22e9ca510d160d6a25cc4b909e101962e9848700ca0e745ca40659742202c0328a53090e01542e983630aa624dc31f8aa703a2071c5d181cd17292e8e31f880b173e17fc44488870f0e237428a856d0a7a07aa5d0c065154e29425c7c1cd171d2e7e28b852e973b0d4423b817b09ad2e6e40188f88f5f1ebc30a4459867211625c4c2d910a62cd2273ca5f0b82139a553ca5300aa0ce44cf4a7194e2071401e475982d21d624f1cea50c1111a62348558824304843b349a9882603a433740658ba60194528880b171222b44d489e310f229d4441867f0d8a2a9a5c4c59b090e222a553c7870c01263e029829081030234040406580ca174c45684870b36222a3d0c9bf173101962438159124e01941a085d306762ab4124859b0aa617145ca877d046e073402989170f2a145446e8879154e2e244c787a080cb121c0324b99963622ac12f850b09d501962e98065115a166c4454b498492160a445c2490b8a0d1a032c48702b201945a485ab0e720924329855308060f0c4308b3a820f0c7440581068f43166c263851c88b3170c0c7829488af170c445406580ca194a1b3c803154e1a12032c5531692211c074840309520f0c2e98249074e2cec00c806900ca0f2c1e78365124e0d9c22c87a104920e9c2e2884708060d8c2f185df1476115c3da829f014e10640c48a71068e1a841f585b110e204123d0c7a107ce1d325cbc0f5020215fa4b1ccd512c60b5216cc61d166a))) (q (ReplayFast.packedGroup 6 0xafc119805f11d10d7652c89271152204c49a80ef01d20d8c2bd85690ae215f45758ba314b6294c4bc88a914b2296c4938813126a03bc07483630ad215f4575835f06ba2634454865311522b4429e8ba314a6296c493840311b6288c49388a907422a144b3896891b7159c0fe8255012a023443885f10466277446d88fd009600ec14e866e931b29440138a570cc2202a4bcca5f1082152c5c5891b08ce28cc3378a57009623843308233063a027c21683f31596272a34ec5550a96154c34e872714ad25a6340893892a31c9c3f74937862e156c04081730a3924d62bd849d14b522362b4857d006a05b40488bb0882f3a0473b8e87111a3a7420b49299152249c409866114b6009c52b406180c2298a109c8a90426298a47bca570aa6015431245fd8d1a19844c6449d893a17f203cc09b00f2109a462c01f0032027c1968426911f01e403f83fe810b02c404283fe910b0c74125868490ab10d404f81310181211e02b82be906b009c52b482386f629da3b7c60910a91d7653188a90cc91d6631f89bf0edd1cf605580a90b951a1e04a80891121076e528868703b60c8231ac6351d251cce04385668d9f294c601883d05b91b3623f85850ff91a663278b9c8ce7092c31943b994b60ee456c834c8c830e4c39c8297148e292a14bc73907260a5a115c08b0ce5088e6508ca30ca2295c11582228be70a1413f81228adf02ac36781228abf060c320450987be245a27dca5114a6104c2338a5300aa049a26aca63144629aa264c6e30862093210cc21907eb013425742d3999a338425282d287472fb45288a53180620f4580430d999a33842528b0485bf24a44d2427b83f21ba464b8b350c1a129c59c8ccd0bd6129434c423f84961e520f2ca5f0a96210427883c10cde017c0898080838f18f4442414b8b820dec46c865a804f009c1ce839f10da298c0f2815880c3170c1a34027838e009c030848d066501860e38a63004e1964454823e804f071c0308a5300aa0ce44cf8a511016298c45483a3004d01ae23382be80c3071c53180610f96118a030c061091a071c23f8a5f19c23a047528a63115217643328a0314c6288c7048795104622a44f88e71143628842528e311d9e367c32989411b66052c1fa8ac504f501860308739191e3a942a9873f038e298c4548e31199a1bd44828a7b0a2e367c63b83191b6622744938653102624e41448e091282251c1438c9719b21bdc32c89f1170a27f40a58b35165a1bf467084a50fc60b7c3d38dbf0dfe39c47678a631a161e5416a86d70d8a1b344358c01182e157c331870517da231446586071c3e37cc2b7406180c2071c23f8a5f19c23a0453188a90ca6251c4938813170a280c4a089fd029627c47388db31d4a22747048d9f094a38c4767827b158a2e42030c1c714c622a40308a511256294448d880b1106204c362893480c3071c53188a90ca6251c32c892710262e14501894113fa052c4f88e711b66100c752889d1c1238c476780611b3e129439e84d5038e298c4548927102614fc6cf8653128e19645c28a03128227f40a585b113e239c46d984031d4a22747048e311d9e338427d8e8100d601342528685099209ea035c1c714c622a449388130a7e338429d85370e7a367c32c8b8513fa280c2d889f10ca6100c752889d1c1221bc7188ecf0aa6211c254836f0a1208e4043824712720c9c31982730f1a02043ae822902f601ac4ea830d0be514262a9884706ea100c29f84fb1d0239c45c7873d094a251c4a0814b1b66100c34286af04f6218426444d589aa14245c8817719c226ac74a827b1d020afc27c804d0ab608cc050887489f7154c53c84fb057e12d427c804d1661186633f8a748b7b2e34040456f8e0e2d1a2b3c17912a113267498b25096a02341e14213915a22a444541e5890e22a45ca41c782d22944495880b0426121c2a9863f038e0794109816914a224ac405863f038e118c24381cd172907965cf84c90ace22b44c881e514f61d922b3c59b090e118c44544c98e821cfc12f83a288c71f2449c416982d22a9a22bc1710a390f4e1e9883482d3115c2318213049601840b44419924e142c48b41698aa622b42438927113a194c23a852f0806178c2ef856f02d214dc254884706de1064262c2290f69115e2cd8213090e249c22b888a88c7084c0e68927090e2e5422bc9ed1025084e1098a5110161a143a0873f04be0e8a109c213154d0d2e1a582208427084c401840f0d0a1cfc12f84c48427115c3ca88270682121c030859b0492118c24384570f2a2edc124859b0682084c03081cd0b56146c268817b0cb2227c5ca8239060e24e40c884c888c7249c44e8567115a03840b484628acf22742e28927111622a40b486530706100c3798b3a8993259c1a844578aa6115a236c4a9069703dc3374213842616ac3a087390e7e097c1d1834b098a294c02a89270f2a245c32983410a16100c23681310079131649389170f2a194c447850a874729445a8835a86972a9c109873f0e82154c5d0825f090e16ac49389050992131439c806117461e54124865306821474201816911ed084e10988030d09084e2de83a308ee159c528834b0d0a177c2f1896d12d625a42cd84870aa6084c4af852f09922e6421283c28427294c24382128b7b11dc2b38a5114a6018424381c5039a2d4a2b3c3a30696) (q (ReplayFast.packedGroup 6 0x1aa07bc31513b2142c43d872d10f20e2452d839f118a03dc52d837300d6078c03840f794be0c840f180f705050c5652980cd14ae154c53d43079226296443d887907121cb44fc88f11226100c285823b10f61cb452c88790712296c1cf8307086210bc03881f1064214542a9854714ae0c5412d430794b610ac213836f012e029c0508a5305ca08bc0668a570aa61cc4183428394ae0ce401e40f794be1c9c4a8896f076d019e033869c81df296c58c839f0a2a14e42018a5b0cde12a41b680f7045203bc55241e38476014402a81e3045d09e652d854b080608ec52c83890cc21e2c51c831d10020c7c127827902f60a0c51f82a706e208cc11485c884f3296c1398279011608bc028866f09520dc4114432185ca06c40f1c08b14ae078c4a841f1885e10cc29c854103e20c5651d895102f60c3a183c053095d0ae610c887b14b221e41c48a5b007e15a42be8a5d0ad602540bc802704e6295c18e866083c705ec0f18b6084330ae42be803f0432253c52883170c850ae64368a5c856b10c41b7883e8507296451e87ee843323042be8569007e22a452e8179035229444f688bf09b908362b4857d04e625cc0458baa8357295c18b878f14a20d043c6892f14b6246402e8403162906a618b8992807f00fc52d411f81ea06a205ec39f0a5d00fe08f81ab007e297408f88b5017a016c2bd85690afa177c2f18aeb056e0b9410a800f006a0c8c04784011262113c10c853d0a8e145448b41ab91d6294a0a0c8b51249029622787e0807f047c45a8a59007e029418a88f30ca5029652c87c1116a282c51189f912ce24e201fc11f02820c845758a5f0a96186c08484e706f6282c08f88b5007e295c05e836314b21f042bd85710bbe178c23382e1014a027c21688ff086a2a82052c46700b615ec2b88035046608540258239014a2d34066889510f224520a0c8eb14a5047e08f8927023e22a4505857106420d8c05e803f14ae05042bd81ab0152032402d848f150a111c04a80350d5a08520d5ca0b11520d8c52c87c114a629fc4b487288283047c52c857b0ae20c841f980c901560c54454803f14ae1f040548a5314fe106208fc0bd00b615ec2b8857d14ba047c23382b7118a00d410a407994ba10d403c8400823f294c52c803f14ae1eb2038ca5f10460e8201fc0bd14b21f0457581ab023e22a445f88c114ba00fc52980cd00e2154c0d8853d0a5d047e08f865280e3154c0d8857b0ae215f42ef85e302822ab40d680c9086a087c01a820d0cb60ec41d98071050506b605380a11755050602e85530362050458a832d0766032432b80a70cb500fe233803e8357047c45a8652823f154c05e832100b6100c08f894514a601545c981ab082606b210ac65b11f506b6529833914a60acc46983090306243a08fc3210af615c42be840314b2047c401403f80b615ec2b8857d118a0adc01a865b007d047e2a981b114b21f0454b868d023e0d042f08141046601f45904141842a19d205ec32106c629643e0805b0af615c42be8aeb14a22acc5c1880514ae0eb40d8834105720f5445a892f04820e7c1ce8919080606b452c87c1100a0eb41a08ab314ae154c2bd85710bbe178c02a82b5017a05020d6ca53023e1b1434781ad007208ec32d8307014e15b421340bd817a19721eac92f0c520f5215cca5d11520ae2190c3210a5a0c842da8321126215ec2b4892701260ff22dac92f14a114b64938a5c86431a0c29688a914ba15c445a857b0642294c52d8467118a00d40d8855300aa16d452881410e621cd4481468394ae25222daca5d00b615ec2b4857d049a00fc1ce8322864314b44548a5d118222fc52d8a590f8215ec2b485df0bc6033452b8689073e2464190824d043e16d43c3432194ae154c0d88a5914ba1f045288805075a1a0c08f86c5064202541ff821f0cea0cb2344c52d117e29643e088c114b62bac066824114ad19d60c1820e8b6b22fc46080cd14ae154c0d888a914ba17d41a0820f00ba15b60c1832c83e3295c2a981b100ba07c2296c6290a5907c652b81f106590e8652d8a5f06f60e82296ca5b15d625241208a568a231d2429743d78c161ed21eacab30482295a15ac09f014a0ad21aeca5302622db2191c57d056e10d415a42b7814a27ca01fc413007e144411742b5806a08ba121c1b10f36295a120c55314f508663fb82ad056a29b20f8c1830e21054652d84670ef1050652c87c1100a2352066c0cd14b1047e54b805c80b7016c52e835f002e004400a8aeb113e296a08cc341009a14c411940ef94be256c45a8a590126294404880951236250c4a2893f14a6204c4738a0101de14b45a0832081df297c511890d053a1a7c52b819103621cc44ac40cd8f161aba063c5470a5d017652b81b10aa6086202dc9350af603a41ae857114b2178c2ef857d0ad2004407789271152204c49388a91236296c201842b084229dc1f981030156016c2a3855314ae1984468831d14a629fc20c82b7141a19d42d08a51154a08cc0a88a3b00820464082405b9152249c48d840314ee1084474866f00be08cc1208a7700be08cc121842b023e22a406685b50282182c0638a6d061e282c344856d07aa0f5c14c81f100ba0c8c02d4241908207f40b9856b012a0902420c0ab14b6296415b89390152294c53f802714ad0c3e18782788743296c52f88410a96) (ReplayFast.packedGroup 6 0x1bb4117803501660a9c14c402b818e00ac52c8a5b004e295c39c86af0302065c0cc80670af615c437d82a1124e142c48f8a5314b623b4468402b8f2a296406d879500ce043c18e802b0dae194a015ca5100e215ec2be807b082600ac04484fc805729440388a59082608bc015873914ae009c52d402b846e29443ca834100ce15ec2b485710afa296457583670d0a00ac3788b570462233c4368653073e296c20180510ade0acc331830911961bcc4fc8a2303ca17cc07f82da821f29643308a57004e296a06dca53104e295c0138a5a818f29644058661106a296a03dc795068215a42b8857d14b200d4059807b0d0a200c4d3829480f71ce41378a5680570d440c8823b14a6294403880670ad215c42be8a590bbe178c5758083045e00ac1348298805729440498a53119e00ac1b0807a805729440498277119e294c06d8a51012609dc1a8819114a616540158137026a2ebc418850509b2281c42b89bf13f225fc52f854509dd00ae151810f021600a4015844f175e20c40638a5a81b70c2408780250ab501ee1fb864a80e32bac1af8a5b002e004400a889e80df024c1fe89311025019e2bd85690ae215f452c88a913d222fc46089ed0f0e11dc5288067019a294c03787951006297437888f902f60adc45e819101661fbc11b822f06be127452d406f93da22fc4608a590f0e1a12036c35f09a1019e52b8a5b0aa629644f688bf11821e1c23b8a511152297404988b50af615a42b8857d0bbe178c2fa8b870a7e0d044678b57054e0a8c4f7804709d2046402d80c9014e0a145c7829080b7295c52d8553043e096c1ca83cf0a4e2372023c8a914ba0d84264403f868204b2001ca5b00da29642be8569007e05e40018a5d03522944575892f008e198452b805b116a15ec2b88241073e06ac106405b929e0e7c1208a5a808f27b4409400380da00fc03381fd15d614f4560810906c6016c2b4857d000601b401f806703fa2bac29e8ac102120d8c02d85690afa02541fc8047115229644958a5b0ac62784330802714ad011e5288255011a08cc04382e515d6019c29e8ac107f20254454806d06c6016c00c803500de006457580670a7a2b041fc8095115201b41b18047073e21b2023c047004a05e429e8a59062e20e40fa8a5700861ce40b6404794a224ac48d8a5b0ac6100c02389e103c501be117808714a224ac2b189e100dd000e55285670ab6000c172823914b206c452b84630cc1000e5288a5b125622a403789e103b618a40378019000614f44f089eb13ce14bc02e85550a96297c03d803b08b901be346866106820e0a036c03f00ce07f4575853d158204241b1817900b615a42be8a59063a11144b98631006a08cc3788a5d03ba296402d803f00ce14f40bc831d088a07f45758ac1021215f42b489730c6208cc3788a5d115202541b182e50a4e06c4291808700da01bc52b8a511256158c48d89e108061e6c03880da83bb202c3e287510ec21d7c528822f008220e40fa8a57008605b41cf8577111105b64548037124e294c43889e10d5d036e1a0828a80fb02fc4ac407194b214443574067807e15f415c816d043221ec52c88790712296c58c839f00b615ec2b8857d0bbe178c033823911820b9448d840300e2256c03e8a5301b6008401a822f00a21bcc0f18a41127e250c4008811168227ec537824f08da288c52d8a19053a0644150829901de0ee20b6ca51062e190a07ecb8b049a044407e83bc81df0f1451d40db80fa294c038895b04322c6452c80671182246c201805b04720b9415c887b10f20e2452d803f0ad215c42be85df0bc62bac06d857d0ad2016c01f8a5b0572019c11c807d14a603bc52c809506b5036e55281dd0682036c346878f10022044222816d045e014405481df0a8e2d3c49f8943040e2b520efca5b073e1454254853904510776529805b05ca21ec52c88790712296c01f8aeb03ba2964330880a83bb295c2a980550a2a0e540ef81dd0889078e330868d068200f203eca59057201f404a809306b501f62b8857b0572086458c8a5900ce230448d8a5b056a21ec43c8389007e15f403e855314ae198418e88a680fb00fc52d857d0ad22a9411c805b0af623ac2b8807d006a08bc0f18b191182246c20182e5073e177c2f18aeb0a2a14e411484a883c7011c2ad40f7812a233a038c2191632019c460891b08060ae452d839f0af615c4575807100b6086452d82b900ce08e452f839f1632230448d840301ee08bc02882be80e3294c47582b500e1077e18e81df11a903de01f888c81df024c4aa821480cf0ae410c803f00b615ec2b485710afa177c2f18aeb0a1621ec3968a5910f20e2452d8b1901de246c45a89e500ce2c6452c80ef123622d443d88790712296c1cf854b01ee296452d854b0a1621ec396887907120e7c1908a7c81ef139c07b8a53019a196452b406794be0c840f180670a2a29641c480a903e203220f1ca5910f621e41c48a5b073e294c0668a570aa629ea07bca5b08ce01ac0258a8681df296443d88790712296c1cf840312260c1c4ec8a0113f603dc489850b10f61cb452c88790712296c1cf8ba314a60a0c19081e301de296c13c87dd14ad03be52c8943127e100c285887b0e5a21e41c48a5b073e03bc52c86610e4e0bca077ca570aa603ba141c87b10f2142c3968a5b073e297c13c8a5700aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15a428c851300fe01c4202407f8ca6100c52c87c114ae0ce406385070f0e296c07f823900aa0274538407d80fa245c1cf8a5b0aa6241203ec0670ca6100c52b8339018e15ec2b4840514b603fc2a9805500fe2d1401a841280e3295c52d80ff00aa01fc01e40638ca6100c26884d3049a146429b8147119a01c452d888f00aa078a024c02714b500de52c857d0ad200ac08e8a511736000c0128a570af6177c2f18aeb0a3a0374494807d06be00dc3568b8e806f2bac2f185df0ad215ec528857d0a3a037452c8b9b125201f41b0806714ae0ce401b89310706156a01bcaeb0bc6177c2b4857b14a215f428e80dd14b22e6c494807d06be295c19c84010baa02d401b8035009224ec031832a80fb134426983fd0a6e05542278a6c80db146c0368b8e806f182c26984d706c2146c2898233019e01f2001c02514ae15c42be826f004a295c2b8857d026a00d452c80030e7e1d040128a57023a2944033857b0ad200dc05280c70672194c201840680e301c432940c78ca61b5c3ca40a580aa296a042c4030ca500de3e583890a160004231897b01b1000e00189bf004a295c08e8a510056019c2bd85690ae215f452c85df0bc62bac3b587650c6e1a143e087cb0f920e2428e850b000205941378b8d0d5a0ce40d584130d3200dc0428285115e171c09740378ec60a84426819914ae03e40a08a5b11b200da042c76305420004528808514be0ebc17084fb14b502163b182a1109a00040cc814114b603ac02a8467112625d41dc403794ae296c32d81690aa6015407e820b0411009608e8a510056000c2bd85690afa296439c80c70d5a0a9c01289bf129223e4152835506fa18dc05283890d090096012811d14a215ec2be856900561ab42ef85e315d600d44a48036804b031c08e8a510056019c2bd85690ae215f452f8025016210140698199032e060443c8b29118a050457483630109034e09b887b122d0096356857d0ad215ec033802b023a2944012800106be04dc437887b027d00960638aeb006a08bc012823701a604dc26984d710f20d8c28c851303521a92012c03514be031c52c8739023a294401580670af615a42b8857d15d6104c1178237026e00944f3810d10f2294413f8285025e28541b08b2909a2171c28c851315d203f2086c8bd0dde23e43354025806a08bc528841300ce15ec2b4857115d621e4012887914be007450a83611652134c3058af5102a2432012c2330612009440e810c814b00d4033857b0ad2000443c884d0ec605b411782a10466285459481530792296c02883b8806f294406e8b8d112e00dc1af84d10a320de201bca51045e009401b893b014a135a0d5c03500ce15ec2b4884f1652249c1fe835f01b105b600e803514a2019c0008879082608bc0b68025109e24ea0d4c2a10b6504fe4bd83fc826f296439c838906ce23e4342412f94a208cc1848045004a04dc09740c7805615a42b8857d04ea02a40634137909e043201bc025008a146c28c8036826b02a43da40d994a20a9406c411f877a12a4025805104660dac117411d80ce296432f811d0f9618aa08eca590cbe202c01580670ad215f433083ad14ae0d0408e89910ca6100c36b80ff01561f4c2eb411d94b2202c1d6834108ee16ac3308067125e295c48d89170806296c1cf893c81b31ab420083fd045e040c11980251275032e32f867d1321031e52c87c10dde0d0414d4079856e08bc532832d0466047c12640718bfa296a015c06714b2036439c811d018e01e401580710196024c1538854819700d420980ca823b043c52840cb8afa15c42b48093019604dc15b857b026a05b4218813f07fe047407a8101077104d609b857d012615ec2b48571035202a409f8134835302a4094416d861200d4119822f008a049a065c0bb01960a6209fc43107fe03d4216413788ce296a09ac1330ab9043e52c865f08ee1f2c31540d980f200ac03880d881ff296c02a8a5915ce0494528880b125e1d544418629027e078a06cca5700ce15ec2b485710afa177c2f1855f01520ce43da826d01b2295c024801d01521ed4151833914b6016c23384050c52036a06ccb3b065a0ffc07a89810859031e03c80670af615c42be85df0bc62e8c32984030152036452d808914ae0ce43da8b1d00aa0a8c02d40798006294c6008257005601c40338c770af615c42be85df0bc6296c5d1865308060ad46cf808914ae323c2a9860d01fe296c2a9806714a629645d18e09086e37d4685800318ee0a241438c0104ae0b6466d8639166e1e9c670800b094a1be41778db31b7e1bfc20f87070ae215ec32982b5080615a42be8e310bbe178c3e087cb0f92204c3f18991126215dc16a8a51080201e46d3886b085e10cc01a82231b762b3c5d784a71c2a05841868e2916661adc4e682810d720bec40786bb083a1b6473b8e8d0e42031c2bd8571035a3a9444a8416818f031c0538411139e08ba063ca5b0f6a2c7413480c681ff1e541a085311676013406d8527035a197425740db94ae296c026855310c223745c783cf014e1312063c549009a0ea2044c5710af6296c52c80670ca62e8c15a84030ad215f42ef85e30e7225241f5873b06aa1abc5288389063a1bc44098b5710f224c420282a30ab6130c12d85490d4a151c1508a8f035a15fa015c06714b200ac3e587c9083101ee2bd85710afa) (q (ReplayFast.packedGroup 6 0x2dd2141ca630b321204030428194460544588866c84f3203c13bc4371c4909d63a0878284df02845a1426d86f6119c21641bd8f0e1d920c2c18503a206f2134ca61073a220208ac36316f1040e0818115099d099e18e86aa84b729fc01c425594be0dec36f424d84c2098c32d40898b5a022209bc37b026d090600f80190dc622a455a80c884331984342868d14ae0d0402a82910b55083e31f880b0d790836118864904cd082e001856084130b446508287051231dc55f8ca283ab16ac0ea411f823e296a042c08514ad081e3758b5e83eb009c53041f1976a29620f4c74d14c107965418a6283c70c14531402592ba00920efc55714f101ae0358a5a83bb2e1c52c41db8c4a295a0e2c47714b106b64458a6283572eb452c41a9970629620c5c49b031506664a98a5c8013271c004419792fa29720c4ca6307d2160203fc07f14b106064fb8a62809f0e7c027408f811e21520bac3e5093905b64e0831882d31a6c52e416589162eda0aac39d107502460488e1c82a3275c5314147803a0064111413f8046007c11141378b9e108a09acacb14b904be1e0805f0cdd04765308471156e14ca08cc95b13ad04365c7847a81ff0d9c52c40fd932e0be207cca0f142229ba075c80b06a9036e5c28a6281b329643c3836681a707a456e40cf94be13c455884ec8197022c123827281770a940ba40a582f216b451288a6812f11fc119858506c20a3a048ce1f10361132044c09104e90216257820f009a0622021c20f00860a4203fc601161e140203ec4030ca501ee40587390bf501be52c87c1081e0d9a033ca070eb9018e52984670249013e150866e806f005c00883030b8a108201aca5b080615fc544834c80571d2452c4025909a0b2a001ca590006294c52d802514ba009c52b87390d5e1f2c3e48938804b29640018a530ad215f40378025006a29640018a5300ce15ec2b8857d0bbe178c02783410afa29640018a530ae2209c52b853114b6019c2bd839f0a4e24544578403006e2c52012c7950f8227ac012817b005624bc2bb860114a216ac031404f809e100c329404f94b6209c02782b50ca501be52d803514b2000c52980670af615c42be85df0bc6246c3148403056a01bc52c8067102501be3ca8827009f0d0452d8a570aa6046459d885b01b500d6010801914b215f401a87c112921e5452b8341167500d6010801f003229640018a530ad215c42be8035054e02843da403594ae1ce41f5835514a20c7404040038ad215f452c804f0f8201fc001800f002e00d403d807c8007296402787cb00ce15ec2b480030826118c52e835f00dd01fe52c804f0f921f2c033862b14a101f62ea89ae800715f42b8856914b2000c52b8739009e1f041a487cb13d6296c033857b08c6119c4098a5d0aee2854044862100d901e63178df480e3146428983bc809f29640018a570e72013c280406d8ab608cc28e80bb0531013e52c800314ae1ce423b8a510106296c23386af0af615c42be8aeb068202a4203829b0096014415382a5046600d41b7889f020610b2001ca590006012452e400380ce000c11c804f000615f415b404f94a2197c315400380ce15ec2b485710afa000c01a80710ca60ce420188c511d6296c02a809f15cd000e033857b0ad215c42be8a5900061ce40878a51009e296c32d806d00f229644758a5b00ce000c39c810f154e294203cc8d1012e0dd421a8b8f082601e2038c1c504762964528835b101618ac497894f0c7e043c065865306721a3c3e5839f0e72100c3648a5b014a154c02a861680db0ce4298404f80922962001ca590092033c033857b0ad215f452c8aeb009e000c4f580c700fe01b42b4857b00ce033c027800313d6031c0428a5b0cb6154c02a80fd067203fc01e80d300f901b6528835b129e1d540658339073e01b452d80710aa6131c28a40d386be223a042c1cd108a296a03fc09501260d6a027c04f14b215f42b4817b0e4600ac033857b00fe02142938abb0b56043c3428a5100de03a40a840b5812a024c1ad407f971e0212036ca5b0cb60292027c17b019e019c2b4857d15d602d403689eb009e004403f404f845e013c063817b14b2296c32d85530696034c528835b01960ce405240d3867201f2067c0670806194a042c0670ae215f41378a5b0672196c02a8085007902d6012817b00ce15a42b8857d15d601b452d865b00aa09bc19c80850079029652d8055007a175c07f407194b60ffc233807080ff211452d407d882608bc0278b4480b7389c407402b863a1bc41394025804a296404a809306b5009652c800314a6019c0128a51101624bc329888310261b143ca40258056000c52980250b56018a012ca590afa15a40158b9b14b6000c529802514ae019c2bd85710bbe178c34286ab170e0d0428e80dd0a620a9c329881310b20ad42f2811900b5018e52c857d0ad22e6c52d802514ae154c033857b0ae2177c2f18ba30ca6100c15a806314ae1f04409851d080a156c10f83f480c71d4c01b8b150306083c067829e806f295c52d857b0ae2177c2f1801b009a21841d281ad0cb900962b4857d14b21ce41f5835514a21bc45cd4003823a2944049803714b21f042be8569005604745288b9b0006009452b80670af6177c2f18aeb0d0a1674024806306c20d7c03e80670ca6100c52b8a590f82167419c80c70af6) (ReplayFast.packedGroup 6 0x29844c4895f13062574246856914b215dc00282db0a66009c28b8a57027a12344ad8983131229842b4895f14b2296c2bb8005004e03bc02b806a827b294c124882706d6191435785890d4e1d5c069828481df295c52c8a630b86296c1bf882714a601ac028882714a62ae455e81e2800b256c531824914c2256c531895f14b615a452c85770aa2261c4c489851306009c1148a590ad2296c530802712b6298c2f185df091a257c2bb85c30aa226244c180050a5e0634529829900ae0dfc1a0837b015215fc14d813d01dd0a664c1898914c229644af8a5b0ad215dc013818d00d6294a114c1930452015c0da82bf04be01f2114ca5b06f6295c39c85c30b960dfc2fc86a90e7a119c2d98abd0f2e14941c3857c831b100c52b8827108e0dfa002c40314b215a452d8a61091a257c2bb85511312260c28d822914b215a452d8a61004e26244c1895f0aee00141a0837f00ae01aa002c005031a184a002c40314b215a452d8a61004e295c39c895b14c6178c2ef895f0aee170c2a889831472157c42b892710de26fc3b98239000a28e452d8019025e047c27283cf01de0a62002ca130472100c52d823305c200141b88b8b110e19bc2b784950c7a015c0288037060217e428f422994a6211c114458181de0f3c2ad4511966e106a114ca61004e295c413851108a903be07782288afb0c0c54e457b922e0c6423d8a9c8aef05642af456992b6298c52e83db0ad115c627e86388adf296c32d85af045d15b619282ad013a0a6a2b4c95b14c229742328a628ac329643a38a9088cb170c124846488d70e0c58b440588d610122afc8570f411546530854b14b5152620186528a8b3384252854199d22e0213ec27d14bd14fe4548a630b36084a12bc257166a2b345188b5c8a7313241fa453198ee19445bb421d89de2c8c328821d18ed0fce37a83f2852713ec27e86f70c720a4a095c12b14a514b66eb8ace8a3b375c57845199bae1c121d0c81f0741145640f8dc08a271e9c1d045058f4e3702104c20919b113fe1048cda801708240054287850e336227ec28719b513ee143800a89f321cc31344f190e61952277c87319ad07e60fc861c89db07e4374425784ae1872140c28114c510ae2158a6087ab0f5453142b985722972274c73910421ffc3fd44c5898a29621fcc8b507f10ece45a83b28917122c0cf44e796e62982219c43314c1046608c8a6286cf0d9c531406780ce298a195c8b506550bce12282f289b319e4531427582fa09d2168c2d114c5090645a8240868f298c2e2826307ce0d1a269c34714c50fce37b83f285272cdc14943f387e60a4a267cce1094a1be2264c2570dd10d2e67084a5069509f60c7827c8753297c23f83a880bf017c11944c58e8a187a1ffc92f0631040e1b0810307fd11e63938478898705c44a5810909ad12461248b8c84b312444a54015802a003412c87328973154427f44af8d7e265a095ca5b08ce08bc32d805106ba0eec095416f85ca05ba253c10909a1011652982330612011409344a18492201a19bc17b012a1f5c47c42bb905e1ce440182bb046a18f419b876702f6145c26842779bea297435f8276893b12e41ac449b94a218fc0e8421d843a295a137c2a7086a09ba245c00311dd120604987b880bf017c034812688f7268423bc6e314c511c6531859b0902092403044658b3e0d1c00184930b19055e0ab8db30d6d118e52c84cb08bb009c52b444d84960d042f2444594c6166c5bd4433836229ca217c3170b4110ae32787c68667298c1998b271185109e70e89071c3d0c8e1ed8322822b14f408a441b8742367c3d344178b3606b2208c5c30b21101619e84fe82e705cc14e43c7878e03ba200ca5d0be219dc1b18ac687bf21ec3c843b387be22a41d981fa87f30f7c4548429086a29721fbca5907120332142c5b10b3e1dec52e88ab0a160a121faca57191a19441b943f38c722cda1f4c5d10ae219b21eac8a1117229742cf83478b0e2bac1a343c988fe106a08ac48702290f164978502876f2b5c32a43b3886229720c2c92b03090ec60978232875f00dc3a543a994be0dc427c80ce874b22d43718a9c87431bfc6d98dbe870f228447a403788ce02a41ba8036870707e430640fb81f604b21bcca57031e240210dc7a70e0636fc20f821a86e7325c59a436d8cfa0d121b5c93314b10d9e4ad84d486bf22b448b4351812a1fa21a6ca59104e12821a5cced1a050d265478a5c866324c448d88c105910a562fb8294865f33342528606865b24ac34586bc86570284120432788ca29b2191c5c112c1062653185c303110c862a78320804b08c42858024864316fc27f431f94b636cc0d387028633246458f8916862b24bc164430d854a0cc2183c63f070d087e424892f14ba2aa43f94085843e0212140c32705010c1631f876485f30cbc3d7417f81262a64422416b82d605fa179c17111350b8652d823307a60dc42bf42db8b5611c216cc75514b101be45f88c114b21e1c03742d589aa297a168c8a913e10b2e52f854509ea033a164c50b12310ae63fc848f121208d215bc82706820b2215aca6312b62822159c5b10b5a166c52e88a901b509d60b3850b04e90a8652b86470f2e0c2a14fc94d14b50a76124851c852b1ec45698222804b22cc012428f90ba266a0b7c22f0c9e05ba145ca5b08ce0dec5194285924e))) (q (ReplayFast.packedGroup 6 0xe7c1ce865b049a0c0c053838d14ba249c03b857b14a5001e52f800708ce294c201802d00ea2c6448d847b08e101de44a8192800f297c1bd847f019e001c2c2854b025d01d652f85cf04fa295c52c8739005a298c0c986af134629741258282805b297c1bd847f019e001c2c2854b04aa00b45298467025e294c1cf839b074a253c4de8a50805b297c2e7827d14ae2964413854b08fe09541bd8075073e196c4578239014e08a445f878b0c020334548802c80eb296452f85cf04fa295c413854b08fe095439c85f50d562a443e48075115200e40168a5d046e029c422407594be152c1bd847f019e001c2c2807d025d00b618e87c914be173c23f837b019e152c12a88a908f600e452e8895046e16b442280cb011612f419883fc800f297c2e7827d14ae152c1d4837b003202840038a59104e00b412087390bea1aac548824b063a1e2404d86051556246a016c00714be173c13e8a5708fe298c52c8739005a2a440708470805b173c1ab400794be001c1cf8a5300ea001c52f839f14a600b452e89270af501d6557857a800f297c2a58a53000e173c13e8a5714b21ce419e8019075201d40608a510bba092c0e2407594a6297c0038d0b180613242e7827d191a14e42b88b3705263384050846706f6152c20285e314c60fe452b8a590e720cf4752881b003211fc0678255086a02bc058844702be0d6467a829b049601d44428661045e202c6f98ecf14be152c6858e3108fe0dec5288bed0d9e0d946748a930742107c03b8a6314ba282c49387d90ced01de666807709761274738840d1c121c1c0d78651162e07cc6d4851510c501de1a18179097a31dc4638651074610346d48e090a2a1c1c098400794be173c13e8c8d180614e427f84c914a6119c75280a11036006452b854b06f611fc19480cf04aa0b2c0038077013610d4057843b0162111c2218a5d1be620c467a8533028a05740ad85df14b2342c5318739115202b406880dd14b103465288bed02161b3c1b28413022e0b0c14d8b3719c20a4c6748a930742107c0688a5d081a382438389270496198452e8a6311523b3c6858e311b662d9c6f981310fb61f6433b40d1906e0d8c25e813504e102b6092834104cd01de52984670142297c2e7827d14ae152c1bd847f04aa04dc216807714a6119c52f837b0b9e001c11e827d14ae152c23f8329019e14f428b8831135e12cc2588a51125e18fc52c873906b6202c04a8767078220bc08d81eb10a20fea03bc5330a5e296439c80c114a202b4528847b00ee00c411780d10606211407880d501ae298c52e81d70bde24ac17f81d50bd223844788ac70a86123c4b68180815b04a405680dc825329645298467014204a41a08a9e82630d0c0bc84c118ee39c432883a3168d0376405866104962662060c9af14a500b6529813108ce028452f854b08fe09542e7884313de023c209827f0251001e52980a102760ab40608a5308ce277c09d80a1064a049401682ad02c6297c2e7827d14ae0dec23f80cf0a960954421843501ba11ec181807714c608bc078800714ba08f423f853d096212dc0ec8a0b12160aec52c41d9896a12c400c85d50686092c18e8660800f14cc29785e914b217b439c856d03ae22140ff800703b1037652f837b08fe033c2a5843514ba028452f837b08ce173c21088a1088e026c156827d14ae095452c8739070e297c1bd8837093a0d8c25e813506fe03721c3c22f00ea15b2060c0c1012a02341ad8a5886ff2214138436596461942133c50104ce01fc339435994a6152c1bd839d0b6507c63e581f08693298c12484d886871614305809b04e1097e52e825f0ac90c0605487bb158621d20fcc1f9166a2b345188382810b021452b42db8682209c20342c983e6088c58b42998d6a1294549428594a6300443b82dc84db2cd44298256810b10d4218808484c7248c4904261962e214c27841e394a60ce446b418d8b5a28a2067ca5f0a96033a0a5c9bf0fe1043612b8365180503be0a5828a800b296c00240618b62065a002c95b14c609240f180ef0ee608dc4ad8a63000a02ac4c1895f13122984086818d04c60d04130822f06ee0a142e1848d0a1615ec4938a5d060201841ac83f104d9098e3ca824b14c6170c52c80ab08b2295c3a385b900fe11543e681b50f9e0d0c13183d511e62452131c0ab149e1a5a0f1c95b14c603bc3b9895f021a001405582630392078c53181cb0391078e52889f314ba228443741cb8a160ffa0e4c5c106f62362077c95b14c6298400280ab021a08e40e481e30a020d0413080ef039623cc32940ef8a9603ba130c26108210a161a0865b049a10420f1c0050392298452c854b021a078c58687e514ae063c10c41e3800a07243ca418d800a0434368895b14c6257c32981cb08f60b2458d81e314b9043600280ab12b6298c529818d0ee6072c34a85c114b60dec1148a6114b6152c4ad8a6314a606343b98005039608e4055848d050a077c086837b0b82194c03e8895155604bc2bc83d6850b294c0c68773000a29640e48a57104e1e52114c15900fa0d22086ca630b82298408683e507dd063652d895f12b6298c0028a5302ce063443d89a3032629740f1c46514c106360558403160617041bd8895151e11ec20c8a5c827b298c2e0844881df296c01b806b86f6119c2b7400592b6298c2e18a5b0aa2) (q (ReplayFast.packedGroup 6 0x63c2e7854d02361f043a980490d0a1eb42d5804303da100c52d837b14862a3c05085848093014c5538a5a80730124530403194b609dc52e811b14be29842a9803112b609f40ee806f0b5606e4504403194c2093413b8a5d0aa610dc6fa811b1d4a367c7408a5f0f82342c7048e710272342c6cf811b049a077439c8c8f04ce0bac3e08795105a1cdc3a0873f14c2000c738827714ba10dc6fa8e8114be38246d98e3103da094c01c86d701b630044ff803104da2c4c27f86390e062cdc20f85e70e0e095209cce3103da0774129806f128e25042d58737018e36cc31a81b918023b3c06d84c9006209b44ff8b13027109f608d8a61000601bc15a4255835e095213bca61004e296a133c00b099d09567188ecf14ba10dc6fa87c101b6194c50289ff128e2504589863516b21c5470a8e29139a08447458e9b1d4a1dba126c053154e296a120cbed0d9d046e52d8a6314c2009c0758a5c815f02bc0f940c98e96122a04cc339060102162e684b880a7296c52880531566298c54d85c50f7e1ef4125880514c2142c4fa84d30b6202140298a511536092c5598a6114c6171408d408594ba1a2c04c869316dd014e528805314c601bc32f8a5106b619f4315405394c2009c52e855300a61f04001859d0371014e530802714ba27bc1ed855314a220142e2858b0916178c2ef824b0e9616743a98053010a0a4414680c8829b1ec42fb814c814f382405342378b0a077a115cb331519029e39580a71c29089e704870b0e0e385421b8df30159029e053851c8447176c213879d0f45086e70e8e1f03fe080c387420f814210d4064420b99ee0aac67a40238046008406742038336067451a41a58346069451a41ff8032006c06741ed80de194a0a6ca4504450346068880e827f04fc0a641cd8d02229444841bf8072245a0dcc5c50236093423a41b382ae37f20d4cc9704d9054e3e08a62827315c41498b37043500b65308a5b004e298401687c114c6092c2458a5c825b089c50f412b96661472092c0cf1665041e5b381d4815b369c05640fb96461ad2076ccd50a81039652f85cf04f9027e529809f13a20492056c515015900b601680e50d8224bc43c820f0cfa1372072ca61005a0e7c3c2834100ae24bc43c8a5314b6119c2ce84dd007a19f404f89c300c500b60168a6300de253a016c0e50da600b2072c0fb14ba1e141a0880500ae1664207892f0c7e0ffc4a7891901ca08b4083815306c607b41fd84dd01da0db2083c1b9040611a416640fb81f606a439f872e82072984243852a81f706cc0d440ed81da03ea079cb071d4a1052075c249074d0396497834100ae02541a286bd01ca03cc360812c80bf040c52e403f8032284a019c41714c500c62648c97191e209c377402f91a6017a006c029001a2974124848a801b00fc666802b037e31dc0e68a57191a03ac3288d0b001e249c68581bf039a295c63b828907ea13f431c8b37191a002c37b82ef005603ac0e383a10052121c52c802f006636a428a80cb001a209c357823f1c62227429f88131d4a3b440838865091637ca006c02904920032007cce1094a16a2006ca59001e202c52889270052121c52c81cd14ae00bc29f800d1026152416d8794801f29640e68a57006200bc015800f153e0adc52d400f80520924493848714b200ac29f800d10261a12006ca51005200fc2cd8b8d14a602a40188011001e003426c8523025500fe0df81cd14ae31dc14483f50056323407581c7152207fc52e820b124e00ac0e68a571522294c52c8803006200bc31f8a9f027200fa105c1311b5206fc0e68a5718ee0a241fa802b191a03ac0e38d0b09fa18e459b8515005e00c40df81cd14ae31dc14483f50056323407581c715223a9452c8803152e3b440ff8a5d1be6174c68584fd0c722cdc00586f705de0e8420f8e3114a639c452d8db308ce18840ea835d164a0044007800d0d6201ac17a41ff839a295c01485c514b2200c54b848704920e3209cca2b02720cb20f5c59b0b7903ae52c838316ba2fb40758c0283b32d740ebc82718050756434852c839f12944b141c78ca22c8c6858ce119d2048e2528a92820f1abc12582bf088a22b403e40dd81ba203a014c0290056041c3424059937e016441781c70469041e11b8a6314b20e2445f81cd14ae00a4015835514a600c401786ab0682041c2018652820f02a4091402994b2298c0188029046e073c1c488bf020e29744938506839f00c40e68a57005600bc0e741078de2041c4988812839f296c52c82b70a0106de246847f05a9069e6d48db30d6236ec6fe851d1c2e1c341748e291c56064e3178e091c21061e04988ba80272984009800f036e10aa0c0c3410535058e40183c2808b294c062804482bf008400f8019063a200c405808114a101ae52d854b00d505761cf8931122d056e6d38504828b0c5c0bc853d027706c441c413194a2294c41e8bed1806342c3288c7719c21692094c42315be10a208dc3db090e082c1c641179b52183a085c53d15810376257827681af0f741ec40d5873e2462015c1cf0056295a068ce091239033e0d38a5a8197029c28c40c186f6173c2338a9481630a9455140af852a2c5a056c52d014f36cc6dd409b94a6028c02a83090186112a03bc0a707ba08aa03ac18709e500b64978918800f297c23f854b04aa173c0168a63000e) (ReplayFast.packedGroup 6 0x154c23a839f078a1372009c01309b22982009ca61007600e4528803d14b2296c021803b14b629444978012808710cc1cf885e802729742d6853d02f210cc009839f0cb614240458aa5114e0c7402f805d00860d5201cca5914b600ec01c802714c100e65308a5114b2202c01e813d125e18ec52f863f03a2116c0c280951b3e2fac2768ccd00c60a1c63b81f90c721bf466a8e811ce23a9452e85ad1bea36cc718848b1a162cdc670841b094a02c4674841f152600e209ec03d14b600ec5288143027906161838a50827b04f444e8a5c828723ac01e413d94c6298424383b5043e0f8c1f0839f03d104b670881ff15f903467048d9f1b66296c0688a8d15da168c301403d807a298c52d803b049229645308027033e297201ec03b007a04b40d88a60826f0dbc1d9412d807a298452d803b14b2294c19c80550076009c1ad8a5d012a02940f08205072900f601e85ab1b66367c5f584ed199a0a1c1a58c0318ee095c66a85450bce018c37e851319c233a452c812d0076294c19c8a5b00aa2984752802714ba37d4685841f03aa29444058a531d02297c7388e31125e04e423388830cbe126c0e58a2714aa029a01ecdb31b3e2fac2768ccd050e0d2c6018c7704ae33542a285e700c61bf42898a59025a00ec52d8e7114c23a940138df5083e296c0138df514ba154c528880b0c7e294c19c80551d02297c718892f08ce220c24d8a2714aa180c5ac80a707fe22d41cf8813007a1eac0db87390eed045653081b1022904b6124859b0076296c5308003090e05941348b6a822b298400184e680bf156c135805e81a739c4752828d1c621dc2065cce1094a0ca459e4063850e099a01dca510076295c1f5403b94c20c54531803b00c6170452d837b14a6072423382cf01a6166c2a58115049200dc054853f147201ac09b8229077a05c4097898a80c73a045308a5b14a60b3c52c831514c6034c2f185df022a018c0fe810b021201ca031c11514a22964167831514c638c4529803b14ae034c2cd8beb09da333414382b50c72342c59b83f31ce2296c66a8c8d18ee194431f880b049214341c288830706003c14c80951b520e8401980eb015202c428a80cb01c237cc0318db3034e36ec75282d4822b0c540758a5c80770b3c18a8a6301a600ec53040d395d6298201dc03b062a298c1678a5b14ae29442a5892f08e211ec070891b080624fc4a1813d000e296452883ff073e1ce42cd80d303fa0d6436640d394a229641ff887b10f218fc40581c5031e0e141ab88210906034c0e581bd05ae1db4393839713821dd40c2812d022904f618a8a630076092409e8a5c822b12b4147403b94c2297c18a8a63059e295c52883ff125e21e443d835d00760c54075403b94ba0bfc450893f06ca07f408a8199006623b447888e101c219ec01d80d3121901ce0bc8a510492166c4058a75110619c404a81b90ab62024025814303ce0784039436594a229644978a5f0c7e1ce44058a750936063c1ab848301a620840de82d70eda270409681f686bb294452c8a570cc2202a1acc4df025d0c5652b820594a2296426587390cbe063c09c882904090bd66d387ed1b7627345998af905e905f60be81670c550b3e530834914a2295c2658a5114b2295c39c880b0d5620a409c865f040b2944405831512720d6c441892f0936072c10282cf0ab20e04348406394a6012c0a1806286af186452843458cfe1f421a1cccd15da008c0ff80cf05820d0a0eacb5903aa008c0ff82c115250ca6646832914ad0cc65f5833114a10bd63848995035e0bd21a1c9ad05610a165f5828514a10b16547836f0ab9088e52b852104460b12164c4e109c6135a105cccd1036228c10582c88677219c0654185830a294211acae104690cc65298c0110ee0eda196c4a517010ca663b865108d50c962e885c50bb10bd673a82f481130a9c04443018b3e000c2498b6285231fb44e682fb0d761b6470889951cee0a441c882aa85f339dc14842f585220aae14982aa85e70e444dd42b589da0fd2156c4ff0c71029e70484370e0e0ad201cc5e71c1207546d382271b7606bc15681ef139a1fb401c80a685ab2c9406787151666094c05382d4849f10f4127862285e30bc40fc42cd859a296c0fa428d9ce20a3215ac1af0569048609089b90c290b3616682f311d600c20edc1db0cb60a7a166caa714b50aae13182aa851b0a34415860903e20b3412842f394c203ac52e42f190a60dca171c1f104a10b6e708820315f90ab638d82ac8243048438e82f914990b5616a8250856b1fb415a42d58fce07c2166c38f05971c6c10883911d010afe73a828c857716ac34242b58e2a273413181ef0557094474d82aa855b098c74d82e30557182412a429b9c4a0bc214ac6db1d310a4e20e871685231074746421184221c5a146c2111d190a0e70b8e2a84fb385438542779c2a38aa136c6f50df1099e27d86f68017002c37b42639d9e1c9212acecf0dc1094e7688724849b3b4437341f19da21b820f6c403068218b20eec0950cc5021619d8084839b073452e41b7890e06da0c3c18714b906e61e38580831f2a7c52c413983e22962075c0eb14c504962e6840480ef091c03b406f80de13e208dc48505e501be0fc84ee80a724fc1314049883e1c22021c9170a0622fc3c5403990360492018c03914ba200c0188a6108fe)))) (q (q (ReplayFast.packedGroup 6 0x14406282b6842b367c08b412d842a0674096421f936e1e643b4421d91ca3822096ce091be629743f68277025a2c2210cc5c7174d08566f980ad104a37cc52e87ed04ee0b6c290420b96ba048a103c9450ca5044e08983b0840b18f41b441f582560abc04f41939c1210dc57b413f9696064c141406585ba30045298b17027e01920f4c377042905ae32782e502d5072e6f981ca83c310dc704812b0076273417d8afd03c1079e05484670589078e10580af15fd06c657e80af804606940d880ae83c338444ca81d5936a1c6c08181d504a1076e0a6825483ab09540e4c14d02fa072440b41d19d2e072414a41579c220a0c4e682fb132a0a4c4da815683971fb413b820b09b507261798e708017082400541bd89fe002a0ddc18b09fd048e07d81228363008c0ff82c081f303e415c4009928600220d4c5c50152266208bc1170365069e05a8a6701a9067e1c88e81102d06662fc8afb0c99055e0a6815705c5063e07d832c831714e426481a8830b3a741c7417d9d3a278a0abce9b0499053674d89e2827b39dc74341379cea1b72092cda90a290456752825282073a9413140ef9d4a184206ac51904f9034620f827c81772df438340b98a321c1a05ac5190e11029e59182c2813f055c28e408b82ae37fa044cb331bfd01ce18e868480df076c52d405f80be0cc2033c80b014d019613083b6806308d452e402d94c627ec50e86688027004c12480308027004c018824b14a2298c4978a591566201452b85070d1a00b4045403b9c1210dc3f640138026298c12480308027296c52c801314a200c412586611015004e5308a5114b2295c018824b05b2154c01d805508ce24bc009863f101604f419c84dd0f2a1a3c10c82390d8e02e432d809f053d00ee528803114b2294c4978013027a0fb4405824b066a0eb446086c5123500c6530803114a229640378a6300761f0454d403b806201bc5318204806301bc5318a5914a224bc52b80bb0076004c4028031116a040c31f80728077295c032833914b201bc528892f017602a41868a6312b6019c52e880b1106296c2a9846700aa022452b83390dd61b1c364826f0076035414f408983c6289c1dd8207026e18a2032cd9f17d613b452b8c8f05e213f413382ad0dfa33840378a5914a224bc53180bb12b6019c6fa8a5d0a5238c45298c01050a019443b88eb043a296c6d98e09006215146748437199a144c2528261083e2cf43838da7015a36ec3f689cd05f60224740880b016a126c75282a70c0608ac08a406580de298c5288a531b66367c52b8a5911d600c42528ce117d613b464782f118020a1443b821d19d233341308b3d1b4e36ec156854514b613f413386fd0a26179c19d82271c1202ec2948e31125e31dc032880b1106126c7528a5d1bea1bac21b80ad04de1fb40a68603139a0cbc59982fb15da03446fe80ee811329440378a6314b223ac49780bb12b6019c52e8a570062296c02e808880cf298c454881300cd02d652c80b50b5a2a9205dc00714b5025e2a78124811305e405d8089012d050e55587b2827b26fc42685fe825f0dec0974115936a0aaa081ca6302fa0a02077c29105563a044da4079932a01e407740d99c1210dc12e406f81b201bc52c85d281b329742458a60811729444978a59100a18fc13a80d900e7294433e86b280df296c0458a61027a295c08a8a530026040c42b8a5114b224bc2f185df00de26fc40580a71106126c0dd8a4500e504f601e8102822b294408a81030079045652b83ea8207022c530800301d62972077c6bf04f102c621b8b4a8117022c26c8a60814f1e4c38f87390eb1022e5308a5114b224bc0378013014e00ac0458a5d0ad622a404a881305ee2022053c06f014e2974436839f0205029e2458a608117122c530406f8026298452c806514ba01bc075406594a2202c032808b08ba296a045c9bf14a218fc1ab871906f9018e00c806280df2984037859b02ca121c0018a5b04d22daa037ca570409018e010877d155a2b9202fcbeb18020a14130403b805606aa009c03b14b6004c0fa8a58802729740538e311b3e01bc0ff8df514ba004c1c88db3007639c45f584ed199a018c1438a611d4a02c44758e091a16017c1758cd50c721c0c59b841f011502c6009803b0132294a045c43719c212941808ce91526022a053c0eb14c101be01d8a5d00de2964528892f14b6004c0538a5107da1bac13740a78b0a298423f81de8117041c17a406f94a201bc5318a530026296c530808b00560e94087408b807601bc5318a5314b6004c10280550aae0de2037ca610076004c529818b00de00ec0098a5314a20ffc1cf828a80df03bc52d405f97d613b452882f10945010e6668c7700de129454940138076296c009803d94b207d2009ca5d002603ac530401394c22944009803d14b6118a01cc2a3061d004e01d8a5b00260454752803d14b229446fa8a5d1b3e3a0452f8db31ce22fac2768ccd00c60a1c31f880b1a16132c1758c8f19c20d2c1788b3719aa106c2f38ce9083e075401c401394a22964405803d1b3e2fac2768ccd00c60a1c63b81f90c721bf466a863f14ba37d40098e8114be36cc7388a611d4a000c6858b3719c2106c2f38ce9083e075401cca511c6223ac49780a70c762d6a009c0130072092453140398026092c52d803b14a224bc53082d90a0e) (q (ReplayFast.packedGroup 6 0x17ac06781f5004100be243801d0006003445a8a590ca6100c52d80c511d6166c009807f09220924067802f0aa6015419c802715ce297405180930cb60884236811f04660f941e583cf0b1e061c2288bae805f367c00688b5011636cc03f8487003a042c009883d11d6300c685810f17da010c4128ccd09920a1c63b8639166e2d9c095826705d60e8471884a5049239c47408a57191a194467081ab004302243658283139a07bc2458a5d1be618bc0d38265132a06bc077401d801a23ac03f8003116a022c52f86530806296c062859b002612441248a23090e007408080210102006431083cb008a00bc0b8826305460aa40dc8831063602d42cb402f8b3609245b540218202296c52b88f70aa6015419c809b005e196c4d4401d801a22d43298a5b080623ac00980b70b36004c03f8491001a00841b1807f001a23ac45a865314b6100c2cd80130922006400e804b0266188402283b9018603a41178171015207b428086ab13c210941e140218122371c6cf8ccd11d6300c2648287116a022c52f86531b6638c4252883d1446121c7388d0b1d0233841a58b370bce020401080ff06c203d45928c7714ba37cc087865102b22fb401a8096816f295c47b80550672085c11040b581c609ca04bc4c9050e099c1758703191a14e43ef8a93104a04ac05a81af0e2a2bf409f86cb139a0322040c59b0922092404085bd0466156c18e8073047a070435589eb03ee293202dc10d191a295c6858a59033e048c60188270269003652d859b002601fc2488ccd14b2121c00185c509421b8c5b28df314ba38c42528249016e02a441e800d1c1239c40458d0b1d02025c0ac8535004e295c64687390412002c670834b166e0bbc493820b1026139c2048db30836300c2808c770a76367c0cf81810ca2042408783a31476179c056812d019e2fb410a8a2f01722734174826505a638440f7805b01dd02de2438a590006294c5b28a5d14b6009c52b87390d5e05cc3e58938801b05b42e2848714b2000c52d800d075e166c5b28b6b14ba08ec05b8af30f2a1f2c49c416d94a600ac2e2848714b2000c5b284a114ba0f941f3800d171e08bc52b823b0d5e1f2c49c408b8006124c124808b06462972093c57f069e0dc4025806c823f294c209811f0ade0eac093410994b2057c2ba408b94b2000c24985c300fe0924252810918ee296c0138a57191a367c14483f511521ce40878bed0706071c493820b0452004c529883d030a194468583a3199a0a1c31c8b3702b6094c1f98513034e022a09bc2a7013a08f439c8249079a05840d28593105e057c0e08a4c811729646d9862f11521ce408786511a1601fc493820b0746300c5298bed02da33347188653102633840d0893f1286140427482b10682022c01f813f019e273436582fb132a09dc17c80ef1d061fac31a8e71052604da13bc265064637ca105ca5910261aba0c2ca5b06f622a452c807d0f3e249c0138a570e7209242e18037102601ac55e8500821322a452d8159021101fe03f8012824f082c0934137826e061213ac80b060909ae1c48a6282a701fc0a94269854e26bc0478447032d098e122845681fb1afc07e41a3904a068a077c71b01dd05ce3e484c48103156c18b8173010104be52d854b025d033633180cc84b7209c2dc825a84c3039c18b80930149046608c8a62803f006400f8021010108c629e8179094e1ff20f1cccd03c5074e2d8859f0ef6074c0cb422b8c6609c42d8824b0ccd08664fd8a62841b22d45314119916a0462105c46d061107f622f832680c719a4332824b0ba2018a0e8c65114ad068e66681a280cb300403241cd8faa08320d5c59b16ba3334670800f09220d0a0d1cafd015e085207bca5d0c06033c47e87f90cf616c407b417d81f605f20d0c5c3147103b62528ce1199a1324143834b01d9039e0738012833f095c52b8c8d0ca2082a076c25701d9063e57e819282fb12945c04175999a132414385390c72323452b8c770ca22d740c7412182420ad209ec363084904d61c1812183562fb200ac59b002904265308003093103fe0fe8109021503be09e817d03a203ba073c2cd14b100c60d081a3006103260f7822a816705340cf817c80ff298452c82cd00fe295c52980c901ce1ef43df850b0165039e52c80c90f8203ac52e40c994b20b3403f8a5314ae209c3db40b38ac2039a03fca59059a295c39c80b300fd031619e8320817f232412940b394b20b3452b8341104e296c06480bf024214f452c82cd14ae032452e88a1129202cc4708652817f00dc2e280a908ce03144cf874b009622f40c080bf14b20b3452b85c50302086423d88270682267c02b8b0d04ea297449380ff10f2245a059ca5b018a171424380c914ba228409a8363109605d43a588bd04c202cc11d87f5039a21bc118426182ea1d2c18181e504c2127a090ca59059a295c41380c914b60d044cf805710522084586827514b2200c52e88a108e6048409a884b01fd098635685b10d0d09766d981068193296c06280c884a7367c04f40b990d202e2064c9ef019109362f1854f08dd08d61e986a283b700ec09640f38206076a077c0ef01e501e603c8192845726540a6881701de08aa0c2c14d030a08ae74b80f381e609420edc1db04a108a66d98824825b2094704812c844f38440ab852901a5031652c82cd14ae) (ReplayFast.packedGroup 6 0x121c2cd810a807b166c413823f14c20dac00980651736014440687390006215c329842514b6251c4a086d5141e001c01e82e680cb0144530882706d620343ff8739000605ec0bc806508f60f6c42b8927137e194c1028a5b128e250436a8007007a0c2c3cc879301f20e4a032ca61090e166c085405194c203ac52e40219c120a8403f8ccd039e295c3288e31001e08547088653132a251c31189c50445000e52c80211b3e02c46f98a5d013e01fc2cd80131ce233347188a61090e01445f684ed050e342c0328e090922007c0c48213030a033c52d807d0c7236cc0d68b37104a056c0568afd01aa076c70881af000627340698e8115b604bc293811b0cb5000e7388e31035e37cc056800700fe004c2cd8491013e007c0678e0914ba20940ed8afd139a000c0f78e1d1c3e00ac1658911033a040c1e8814c80cb2984685807f199a01445f684ed050e00846cf80b11be629747388e310c5e296c6d98027104a295c64682b50ca2019431c81ad01f60cb40568251035e01c405789cd016603746858d9f013e01fc2cd8013199a124400f80cf001e2bb2038c0b11be6027c009807f15fa008c0ff81ea80cb004c09186ce80a3202c53084870162297403f859b0026032c529805114c202c452e802714b5014652b8739049204b452d85e30bbe143430081c5133e12442e2806502160144025844d03720c0c1b780710985032e0658a60804302c452e80e300422fb452c8a6101970fac52b802714b500860588a5d00fe33340658a6100fe333401082b504a9032e52c8a6114b6009c06541238162227452e40e39806298452c80b114ba01fc6668a5b004e14e468581ce81630f6c2cd8a61090e042a04fc249013d02be09f80b114b9027e52d809f14ba298424380f4813f038c6d98d9f00fe3334009831718ee0a241438a5914c2121c6858e711c62009c44e8a57191a06b4601865116ba067c0ba815b104a3384007809f034e06cc0d789cd024601fc009859b0922038c0578a5914c222745298317004e295c2f1831b019e08b42db813682472bb404480b31c62272407a8df281c7298424380f50026342c03f831714b2298452e8027199a0c7452b836b1806067c6468c7716ba37cc6d9807f199a004c685831718ee0a241438a5914c2009c1fa81ad0c722cdc08380d11ce2367c0ed82e91c62273452b865119c2048c05940af94c2121c071409f999a04ac057809e82af08540ab405f894a33840f9805f17da202a089c113078100ae70e8e1f10360bf4488801b145a0844081814d03de3a0423f85cf00550746529805115cd048652b8739191a062c0eb812083470a6c059ce71057e0b2c05981028247382409188251c2227240f1899504362bb2091cccd0246068a02dc1d100b5095668581ce803f092400f42539c122b6c3f64251815a0122126c12b034d08f60bc8317144a159a116c3cd02c20af45458bae8453372443e80f6842f008c0ff893681a303445338048828b051400941b3827e085c0d9422794ae32340984221812a2eba094c461087204a210bc0eb1be508066fa8a5d086e01220fbc5ad071507d663b87390069073e67081ce83e31f7c0f6ca931a1507ae12481ea819731dc14483f514ae1944646838301f6032a0d5ca53180620f413d41a9863a0d320a9c2a31655049e201812714b504560a9807f0665040e0d581150205066e1cf89168007114c001822680cb2b8c0d4405f80ca017a018c19b006105ce52c817314c5079652c825b14c506660cc8a5683b3166c1598a6283ab0cf412641bf9292298a0a9c153002505f6666817c835b18e41f98510833f31dc0cf41ab84a2095400181f0803b007453141578006055a08ac0030229034e00180d2834b06fc53140eb800603aa019c003006504e609c8a628313000c1a4418788f2298a0c2c003068d06061f48a6282db0fdc53141658802298a0afc35114c5052e1e28a6282830e94531413b8656298a09ac003031104b600184d8821f043c5314047808e298a08fc14114c5042e00181ac8203000c0f240ff958e298a07ac0030e0103ce4098a6281df23ac53140e38006160a064c93914c503164ab8a6281871e9453140b98cbe298a05bc50714c502d61df8a6281472c9c531409d92ca298a04dc9db14c5025e4608a6281231f2c531408b9152298a040c95b14c501d65008a6280df259c53140558f92298a021ca630f9622c406d403594b2076409a402f8d7e272409f8b6903aa0afc74082cb072203ca015c54b06f6161403a401d91520562001c00314c10036201891a8007296c00982490006122c52e40038006295c52c80268007296439c800d0006121c5b28a5d140e166c1a986e3049229640458a5f12b6249c329856b032e204c10086850a0220343ff8337045a102c0a5400d803a294c475800c8043039c2cd8249090e004c18b853d01fe05e409d8936803b00340098a59116a23ac329840314b60074015873914ae154c02a833915ce0274051806e803b003445a8a590b360924009801d004202340af81090d0a15cc4968812804300bc6cf800d116a022c3298db300fe121c00e810b002620f44758c031a16043c5f68043104a3334264828718ee18e459b8b6704ce0bac1d080030806296c062859b092238c425282491ce23a0447b816504c609643288c8d054e14dc29d8ce10356))) (q (q (ReplayFast.packedGroup 6 0x296440587390d55015666681b10429000e00187390d5e024402a80c881ef000c52b87390d5e015404880c88087000c02140b7800602da00ec003003900be001802e80df000c03740638006018a07ac003023103ce001820b14c503be001817281d7000c0f240e3800608aa070c00303c100b6001802c81bb000c0d24029800600a206dc00302710356001818681a7000c0c040cb800605b2062c00302c9030e001815e817b000c0a540b98006050205ac00306cd02c6001813a8147000c168409f8006054204ec003021d011e00180468137000c08f409780061352045c00301b5020e00180fe8103000c079407f800603ba03dc0031026298a03ac003019101ce00181be80e3000c062406d800611da035c0030185019e00180b880cb000c2ec4061800602d202fc00304d5016600180a28093000c04e40458006026a01fc003041900f600180968073000c04840378006022a019c003043100c60018080804b000c03a402180aa000e0018a5d01d62982001ca6114b629640018a57004d007e0d38200802f333467084a503e100561208a508007000c52c4011843e0a5a001c00314ba03ac5304003800603ac530400380fe333400f889d180613241438a6114b6008431c8a531b66005c6cf8e311be6000c4e680251a162cdc2f38b59015e2bf40e788248007000c6f9807f199a007c44e8c0309920a1c1338d9f14b618e437e8a531b66005c0128d0b0e062cdc37280d0800738c4229801f00223a04009889d14a6005c5308a5b02aa0144001801f14b6005c685807f1be6298444e8c030042294c6d98d9f199a009457e81cf1049000e00f862f1c622654009807f002a2984243859b0006215c49388a11c2200cc124823d07ca0254212816f0aca25ac4b88191043a238c34f4011803e22745308a5b0026294c45080170926125c04180a900fa0042012c07f0492000c42b89271142004c18b802303fe085c07b855b0b6202343fb88ff032d0046008806a802f298400f802514c2007c00b889d01d62972012ca53113a03ac52e4017802e03ac53040179806129452e80170ca231dc12b807f199a298452d8027191a2d7407d81ec802f007c52e8a5b000626fc493885709d62284018801314c2020c03e80a9002e124c2a5837b002201ac11d80250dbd005e03f801f14ba18bc6018a6114b6009c0ba8d9f1be6333463b8289050e099c31c86fd0a26094401c8c8d16ba36cc328803d001e342a008c2490006004400b83e502022064030403180fe333463b8289050e099c32880131b3e298400f8003116e081c5298c03107a296c6d986390dfa00fc01880eb14c100c652e8df30c5e249c0138031191a05d45f68513006e06ac0248131007b367c4128e8114c238c40d98117139a0bec0228a5b007a004a022c05f00a100fe530801f116e194c52d820714a6075403f8249000626fc39c80130b86124c2a580450006007c45b806d14ba249c0188bed0ca231dc0ca82071806095c03f8ccd0ca6296c5308027191a2d7407d8289050e099c6cf86390dfa05d4289831902b218bc6f985290b8609242528db30026294c41e81670e7238c467081ed104a00e4128832f0366045c4e682fb00b2070c0398b3f007e08a457689c90526040c0a682f904ca342a02cc07f049206840018a5d10ae249c00f816914b629842a585c3127e250c4df87390026097c524856311fa23fc2d88a1100b220bc4d787ff148e049c20589c5046901167418045125e09d40cd803102f6167c09a829d0212177c032404594c203ac03f8ccd18ee0a2414382671b3e007c45b82071806095c31c86fd0ca20bb40be851317da194c6d98a5b0026294c41e894314c238c452e8df30c5e009c01b8049191a06ac4128ce1065e045c0d989cd05f60144022805e80632974033803100f60d12036c0eb14c101960dc812680bf2bb406e4051936a1c6c0e48102808b007c52d80131142298400180eb02d201142d881d304d2180a022c02303fe01fc2ad82491b92371c44c87130026000c10b81c10c8226fc52382de807b07fc0118161079a298403f82490b8a07540548593042e04dc03640399b66041a00fc01f14b100de6468c7702ea09ec08340218a72009a00fca6100263824001807f199a38c42cd82f3090e342c01b8a531802209c2648287008a194439c836b07d608fc35087ff101a2fb401c8c770a6218e41f98b3714b6009c646819f16ba0e846d98b6710ae249c4df8ce1001e124407a80070a7e007c46480bf019e37cc0ac865300fa008412681cb139a0bec1498103029a26d4740854b025e211c170803d061500e652d8a611a1601fc6668037180213241438045004e14e431c8b37191a294c39c801303ee37cc1b5875b0a7a05e400a8827047e04b42ef85e3101a1ffc243800305e6166c7048e31124e073c6d981ad0216001c29f8039020e0f941af830b02b2246c03e80d105ca02f442386c3128e0b1c7408c17049e017c0ab404594c203ac52e403794c200dc0758a5c807b1d5c443403794c201fc0c485df090e14fc52d81d5006e166c085824901ea004c2488467007a020c0018857124e03840ac8051008a08cc117804b04c6101c0dc827f0952148c23e405194c2296c0ea80a90b8a01fc124846700260dbc09484230222110421f88e90cf6151c110403d80a211ec01e405194c2) (ReplayFast.packedGroup 6 0x296a001c009000600e401080748007004c0018a5314b6119c00b8a57015220f46018011199a32341048c770ca218e40048d0b166e1ce402d8037003204941f983a11b66232405f801f14c205642528ce1003a39c40e281d9167e19845f6899f03a22bbc02580230c5e06dc0128027002500966f98215015e0ba4718802e8047004c59f8e0900460c942468025004e37ca011ce09119239c40118247048a21146f98e31042a1aec35f81af139202bc07d4023802638247388b8d0212079c1298adb019e37cc174802301121aec35f81a2804f024c3a181630b4e05c406440259ce2085435d86bf015e2d5417480b305362c240ce802a8007005c52b80030011008e0448022803b002400e80370035008e07e80d91be50076530800714b500663288ccd1a1607d400740118012298452d8115000d002600b8a5700e6004c68584a500222fb46cf801714ae194400c8a53107a300c52e85ad191a33341c58c77001233841584009802637d46cf8017191a006460181bb14ae19440c58011002a029c5308a5b1a162cdc0e380ad14ba16b41c58227022e02bc21b81bd0dfa0e84128800714a61afc5b482fb001238c443d887900f2017c02880b3016a030474040098026367c52e8437002e323400c8c030376295c328818b002200540538a6114b6342c59b81bd0dfa071c1d08df504a202b42d6838b044e045c05786bf16d20bec0038a531c62007403c893100a202cc43f8e8100620d8c06080b9013e25dc004401d9c62245c18c819301723a040284011802600645298a5b08ce005c52b8739125e02a40e2806701b60244285834115ce015c05b806a801303d4012803f006200b405a8039002e295c00480d50e72142c04d863700a6004200cc01714ae209c39d8019126202dc02f87948033005c52b88270032004c03f8a5d012600741cc8db314b60f7443f8d9f086e382400b8c8d14ae01cc666820900161ce43508e310b5a37d45308a990902233c0bf865b099a131c25e84ab005239c4749852f0aaa152c31c8a5f1d021bf40cc8b710e060c4c0d78715020605340f789cd0fda2d642f38b371a1500760098a5d00fe21fc6cf84371c12005c6468a5700e63334104800b0e721a843288e310b5a024c6fa8435003a159c24088cf18ee13340678e710c721bf4685803500b62cdc007815b04ba144c08b80bb007603640c981af0165007600b8a57104e00661258794802f005c03f8013154e296a00bc01714ba298452d8026802f004c7188e09002e367c0738ccd14c2024c21b85ad047a31dc14482870696296c6d9801d154e27bc0138d0b1bea2cdc18985e700323a04011806d008e156c01e87a904661144047826f029202c460085cd0b76095c4d981cf01fd008e0098a5b1a162a9c07380930b5a08f463b8ccd0046073c0fc825717da3004497807b018d008e0098a5b154e194c4a0894700323a046cf8db301ce333404985ad047a31dc1448287069629846858b370bce382400e8437004e37d418980e513de38c400b8ce1104a02b401d89cd05f60384028802304061c4c0c9855b0a1e015438a8103029a07bc7388031007a033c5b8808f00c61c7c6008033004a2d743208c8e807b004c530855301ce060c0bb8b8d04e20f0c12585a703520aec3a9898e8033004c52d8aa7002e298423f8019046d00766cf801319c2039c66684a504da342c1758513166e0d2c143828904c231da00dc0a3124e01ea00cc37b0b9e10d410780a10285005e0098a5b154e004c03f8e0914b6298400b802714ba10dc6fa801b003233840738ccd094a09b46cf8c7705120a1c1a586fd063e0c4c718804d1b66026406180f903fe051c685810d166e073c2f388250202038422784511d0216b423f81df098213dc27a87e107861d3c0fe808506d60cfc293812e802f004c00b8a5b0132030c53083170082017400e8105126203bc05b803d02ce21ec0e6403d8026007452d83170082005c04c80c3020a24c405b8a6100ba209c02f8794803b007452d8a6100ba209c0268553013224bc1ef80b700be03bc07585010d1a037403e86530efe1e04027812f128e25040308b4114bd007652d8a6100ba0e7c00e892f07be02f405b80ca803b004c18b8a6114b6005c020839f00ba026406181051262057407780b7007a073200bc01314b60134530855301ce02640618069002e0c5c46e801d014a297200bc01314b629840138a5d00d201342a9801701be237403b839b073a1a6200bc01314b629840138df503fe367c6d981331802039c63b80ed0bce2d6412b801b002e209400c8ce1199a129413684c9050e0d2c37e831f0402294c04c8101802637d452e8e3100fe0384740847f10fe12fc0ef40ff904a038204cc0991d0233840738ccd094a09b46cf8a61028a31dc144828706961bf400c81ff028e006c52d8db3063e009c52e8df501fe004c52d807f154d03fe70484370626342c0868b37039e179c4128e3101c103ee5aa80b2813333840738ccd094a09b46cf8a61028a31dc144828706961bf40ff80fb0132300407682570a26296c6d980270bce29746fa8b59040201fc6d98e7100760ba46858e31039e2734412818f016503ee04c8a5281f3004c1888225029e054a046c013011a1f0c11e824b03b1021e00985a7085e021c0b5822e81af012c4cf40c9802608bc06b88328123)) (q (ReplayFast.packedGroup 4 0x2984001853d001200dc493865300ea031404088df03b90036004803700fa004c52d8a611a16001c04a800514be00c4738848d0022000c0bc818d1be602347408db30a7a38c400b8c8d199a08240058009006e00640098a5b14c20044004800514be00c4246800302f214f400b8a57124e1ce4006800514be002401b808103b100362688363001a0114357850114a60d0406b4019964a00640438375003600240028a5f00de16c40218074803713446cf836301e2249c175867b03f61c3c101870306962cdc2f38b5901a206bc38a8103029a07bc4e681db039e048200cca61001200dc0028a5f006212340018927046608c403d81d8800f004c004800514be01bc0088003047a16c40218074800b296c5308005000d00360098037047a249c4384005800a002401b8158800b000c52d8a610a9611fc08e8a7d000629840bc853d001200dc00c801314c2005c52b87390022000c23f8179062e14f4004803700b2001403780491312260c00d882714a600341528a690792038c2d8813c801b004c0088003011a298424b8a5b0a9611fc0048037124e003403d807503b208e43fe81e90225006e0048037002e01c422a81b5124e245a00cc92700320024493801714ae1ce401b80f28033294c00d807b1592090c06982c915e5000e0018a61000e) (ReplayFast.packedGroup 3 0x14b2004c0028a5f14b62984001853d0022002401b801714ae001c00580010912249c040808b1592025c0328083047a174407480f1012a01f421088d101560334529400b8026002400b8c8d002233340058209006e0d2c2528ce10032300c0c587df17020bbc20d800302f206346f98db3000a297c68581cf020e034452b87390ca202345308a5b001a021c0678e811c62027400a800f042a02bc4e682fb00a227246cf8aec8033002400b80f6801b004c00d40078026296c0018009002e298400d8013000e001452f806f091a00440018179031a0064006401b82aa03dc5294019812a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080060000040200004000000000000200480100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080060000040200004000000000000200480100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080060000040200004000000000000200480100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 90, 101, 154, 173, 182, 205, 206, 219, 234, 250] 0x4000400080060000040200004000000000000200480100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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

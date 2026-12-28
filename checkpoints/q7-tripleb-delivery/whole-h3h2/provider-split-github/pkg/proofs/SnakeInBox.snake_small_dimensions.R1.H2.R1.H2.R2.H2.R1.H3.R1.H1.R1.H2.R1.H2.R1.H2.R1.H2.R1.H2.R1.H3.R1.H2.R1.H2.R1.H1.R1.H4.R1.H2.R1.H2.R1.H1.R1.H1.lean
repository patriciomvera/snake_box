import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c69857)) (.fork (leaf 0xf21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1288a0)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43a85d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc2d7e23c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xfb5ef25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1d239452865)) (.fork (leaf 0xe618c29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xd618c2582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b124a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d88a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x111197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe7dc838e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcdd94242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff260)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43b869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc658523e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5d64234)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1141fb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12589a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c63867)) (.fork (leaf 0x102175) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcbd9031e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10c145) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x10ea1b)) (.fork (leaf 0x10f19b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xeddd4254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123816)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5a034)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf95eb25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x131832)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101df)) (.fork (leaf 0xe21bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d418)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19a2b44680d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c71867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d459833) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1308b0)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17626c4581b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbfd782ee)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf85e925a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1021c437831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c668cb)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1298a2)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10e1ed)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc758723e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfedf63ea)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d439865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf05d9256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63d479873)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c45782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c416)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdbdb024a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12d82a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394668c5)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10d197) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe75c738c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043f841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x121892)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x106a0b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x110a1f)) (.fork (leaf 0x11419b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xee5d53a8)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdedb624c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12e8ac)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1181df)) (.fork (leaf 0xfe1bc35867) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120810)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf83ee)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5382f) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e41a)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2444680d) (leaf 0x142854))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021f42e83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x130830)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x108159) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc357f23c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb255d2b8)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c336)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822c4578ad) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdc5b1360)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf7de825a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437869) (leaf 0x1378be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x117197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x129822)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x20220438841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1035ff3fc)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b448831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43b859) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc6d8623e)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12b8a6)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x141852))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x11318d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdb5af24a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf5de4258)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121812)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45588d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1025fd3f8)) (leaf 0x1181d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12781e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4561234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x10f1fb)) (.fork (leaf 0x11219b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12689c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc53827) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12e82c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1318b2)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1121df)) (.fork (leaf 0xe21bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc8589310)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xffdf825e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b452825) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3b86f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcb58f240)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x101dfc260)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc3d802fe)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x107145) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc05792f0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1111e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe95cb252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10f1ed)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xe21bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758730c)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f725e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0x11b806)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf0dda256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5388f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10a60d264)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdbdb035e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x1de1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc8250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcd593242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x102dfe3fa)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b875) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f82e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb5563234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1121fb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeedd63aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11e88c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfadee25c)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeb5cf252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1005f925e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x133836)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ee70c82b11c3512e636b8a490db912de4a789b0896b283c19744b38b2609e2258c685148e19f2257c8c911a226841b784148957180c51d8604894b1e6c3ce89b0892b265c2f18a3b0bc1120e3c78a550f1911be46488d108de2682240c9970bc21df40f7844c88fb1ca44958866840f081c4ce4405880a267a101c203133911ee1ed89ff07b911de32789a488df0da420c446d84fa1134398879488d715044cf4289851e0a22231c4410886180a22fc9970a0218542f5445d92aa19ea22ac2870c8e15e42b8445382560f52227c7070d421a7c226c79f0f3209f2225c99d039a058410144458a021e7c3bf443b86d611ca21bc37b086312742344403902a100a203c343065e0b3e16782d104ed10161e887e90807206413e4289851209da02dc05b0cc510062a08993018a0ffe06f80e104f50ff624f846887c31edc3dd827887a711a4165c2cd059609da1e8c99f0fca09343f443cf9c76392a16bc2d718f10f3616b8c7687970b5c63a43c985ae31ca1e2c2d718e103360668b8a875b03345c443a5819a2e1a1d0c0cd17090e660668b8285730ae45be438f85722dea1c5c2b916f10dd615c8b7686cf0ae45ba42bb85762d7a1a9c2bb16b90d3e15d8b5a86970aec5ac434985762d5a1a0c2e116050cfe1708b0086770b8457f433585c22bf2195c2c115c10b6616c8ad0863f0b6456742db85b62b0a171c2db15810af655982e3057a2a92186c2e315410c2e4c8874086132634283412f931e04ba08ac98b022901864c58060850b0a1420e42f98f860bce1ac832c85db1834514860a85cf0b1c13b42e58c2215fc2f442dd81aa265216bcc6d000231ba16acb610b0e2d8a15fc347066500864ca80d10042035a15dcb53050e2d5215ccb7116e6166a15bcb6113be2d8a15acb8d171e054e0a985bb132d03365bf82931701002e0058b2d1679002e17280cd05c22c1416f8af705ba2b9c16c8ad705720adc15d82bf05aa0ad40058e491c8e299a005c00b14e90ad615a8a8285ab0b5454642bf857e2a6a15dc2bb15550ade15b8aba85730b5c56440cd85c20b7c16082d905b62c5c58c8b0716122c0c5798af515d22b8c5688ac3019a0af415c8aa3154a2a7c549815f152103365598aad019a2652172cb1b16510b8e1718a8f04fe2a42171c2b915250b8657c828d15f50b7e16082dd15c90b0616f82e105820af415c8ab5156e2abc5518aa5153e2a4c0a28a9085c30b6c56242df85b22b4a16ec2dd05b60b5c56342dd85b22b5216dcabd00062afa16ccacb05022b3216bc2b705822ae215bc2bb056e2aa215dc2bf05762a6215fc2d5057e2a2a16ac2d505ae391c7228a6485af002c53942d5856a2a02160c2b7057a2a9a15bc2bb056e2a5a15dc2bf05762a2215fc2bf058239147218a628583002c53842bf856a29fa15ec2b705722a5215bc2bb056e2a1a15dc2bb057a390c7208a60857b002c53742bb856a29f215cc2b7150a0ae415d8e3f1c7a297215dc00b14d50ae615a8a78856f0adc15c8e411c7e297a15cc00b14d90ade53d82b5931e29da005c98b14d100260048a2500150ace0048a2300150ac60048a2100150a960048a1f00150a860048a150015001e00489fb0015001600289c1000d0a4e00289bf000d0a3600289bd000d000e00289bb000d000600089b900050a1e00089b700050a0600089b5000509fe00089b3000509f64c8898d135909ee4c7898b135509e64c68991135109de4c5898f134d09d60058989001109ae4be800a84c325e4005425f92ea002a12ec8ed0015096e475800a84b320fc00542578eae001a129c755000d09463a98006849f1d44003424d8e9e001a124c749000d091e3a38006848b1d1400342398e1e000a10fc703001507ce2d8800683e316bc00341ef8b5a001a0f6c5ab000d07ae2d4800683d3169c00341e78b4a001a0f2c5a3000d078e2d0800683c3167c00341df8ade000a0eec561000d076e2af800683af157400341d38ab6001a0e8c559000d071e2ab800683571554003419f8a6a000a0cec52b0005066e29280068333148400341978a3e001a0c9c51d000d063628d80068317146400341898a2e001a0c1c4f5000505c6279800282df13c4001415f89de000a0a2c4ed0005050e00384eb0009050600384e9000904fe00384e7000904f600384e5000904ee00384e3000904e600384e1000904de00184df000104d600184dd000104ce00184db000104b600184d90001047e00184d70001046e00184d50001045e00484d30015043e00484d10015040e00484cf0015040600484cd001503fe264800881fb130400440fb896e002207cc4b5001103de1b3800881eb0a0400240f384fe0012078c27d000903be13d800481bb09e400240cb84a60002043c2490011021612380088107050c0024081827e001203fc13b000901f609c800480f704d400240798202000202fc0fd0001017607c800080b303dc000405381060012028c0810009013e03f8004809b01e4002404b80a60002023c0510001011602780008087013400040418096000201fc047000900f60218004807700fc0024039807a0012010c03b0009007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x273c17f4669933219ac515866881ab035406c44b989722672234c469134911c623889a487ab0f544d146678cce2662332c66513311b2e00387068bd717ac4cb46c980021c52362c2a511dd1b0e43489a085630ac44b046c1800a1d62262c2b30989030606089928d7f1b644ce46bd8daa267235ac7eb133d1abe3f3899e825f166c0974255800209522a5c0771322152a356c7e9133d149e0018526875f0ebc4d046a9850e0412352c28100a903160628992817b02f44c940bf817e264a061c0c31325008e13f8022876f0edc4d043b3876626821d8c3b113410ed61da89a087af0f5c4d143df87be268a1eec3dd13450f6e1ed89a288af0a9422b41818302265a0bdc17b132d0126001804882ef05dc4cb417d82fa265a0bfc17f132d15c614385708497001c12546a390d62682350c86d1341179e2f389968bc317844cb45e98bd2265a2f1c5e3132d1a7e43789a08d370acc4bb46979236269234ac91f13491a4e36d899c8cc7198c4cc463390ca268229bc9211349141648e89a4899724644d240d381a62652068c0d113290826104899c8417082c4ce44b1850214da1f9c6d713390fb6369899c869f0024265433b87da0fcc4d742db8d1612c2016c02d0a0a265a048c34f01222d245a58b41167e2c6c4c980e716562cc458f82db160e0274584409186762cac319899316362c7c16d8b0701222c2233ac22b041919864ce86d5147e1b620bcc179132d028605380a104ed195e1a383308cab265411b803301a118665e18619178911f623e89a086e70dcc13b464d8012132a06bc0d7132913de13f875d0a2613da325c993011e039405f4645903e209c4d845a98b522ac219dc33b166911fe23f8e0e8c8311fc706463386762cda15ac2b515b9165e2cb8aec8c63053c0aa82e68c5f267c39488310fc918b64cc853f0c57266434686668c2f267c1a386138e521fb2154ccdd0552337a307cc150d22305a305c42908860da420d46019a5a206c69745f98f061e044648997005a264a2fac02104f517ce31381b904fa001413d45e598a608d462845d99846305460b89f68baf33743d08cde8bab20844d845d380ee01cc33d45c1865a275c19b44438886268a2ddc27107bd16ce09583dc8b6314fc41885af889a163c13e45ad815208322d5c929124a26c2218c53b133d0f661998a0106590cfe20d8a0308250cae40b881313610b863dc87bd05bf10c44d242c1932603144e280c0857711240a6841e846b1bf44ce823513290ae64ce821304090ade0e781cd04ed036e1ec89a2819b09fc27b40c7933219ac51986668163265416e89cf01b5002e15b85ab019a0ae416c8b6f05760cfc195800b05820b7c1708b4f16a22c6c0638b07167e2b640588992818f2b8457a85ad160e2cfc57480c7132916b65818af116022c545928b2d16710cae1958b1116362c8a19fcb1b067e2c9459d800b16a116ae0ab8b98856f2eb45d585ab17360adc5ce45ab85b22dac1c783ad06a7055c5cb42d986a616ac19d8b3b05b20cfc59345ab969a0cec5968b3486770b6458d8b2285b70af458642d9857a0cac58942bd867616ac2d682d905b616a415e45ad856a2b7a2d5c59715dd16a65568515155d169e62f800718c1169664c80051935168e653875f195116864ca8d6906ca359a28cc519134237844658dde8a33377c2158de088ff1464705847f1c11146628c89a48b3f38ac1598e2c868338cc0048e34867f0cac58a83410b2e0b7c579432b867e167c15a832a8b3f165c57842b595b2266456d846a82af2e340ab8b8d056a26742e08b8e82af265c0ab8b8e8b3b32344d18273191516662c286628b2f2ba403b8aea8b2b335c6758ced19ba337c6688a091991164639387ec8b1f1c8c3c14577905e20b44d8456f8d1a1a2c226456b933216144cc892d0de219a22b1c669133115764cf853f105615722b0c999125e19922afcdbf07e237020f0c99903ca0784332419b8c0e078c0cd827c8abb267c2ad8a570fd5156e3f1899e8ab319844cc4557837626ba0f1c60303c6181a2aacd2d1a5e20a44cf4541934a245c52b891e85cf0b0c1734285887e0a1223fc47f0a8226822a8c2fb01de0c022a4c27107a9150e2f2899682a7054c2e0899c83d307840f486048a8324fc4cc453d885e053c20a4539811e265204bc3e707d209ea049c093012e09da29ac389070e09da299c423085a26ba298c7af0f6a09f2297c7e5133d14b643389a08a572094415827c8a5318844d8452593420fa408883b28a47106c50384148a4326841f481110769028e4ca80710146035a28fc9a304da0f9c28ec3df13c20f6228dc6310c5e26c228cce091c1624c44cf45179c2212a4709450f97922f7a06cc0d9132914364ce85b70db9141e1bd843f082513e63f6899e89eb0dec279c441082513c62c9867a896f251c25b4205840a2672277c413142e105a276c369134113ae6f982a51be913a64b2897e89cf27cc10244e584fa138e39187ec89c3251c4a784a481ab26544e680d489bf246c524892080ef01dc4ca44dd9a023452150cd75054235da269ce1509a5136e39489a089b30b1419644d786f611a226ac7c7065912ee25d8e1e89a712ec70e44d18e52267a267c6130c2e26c2264c2a5099113366df83eb1b81132621083e3086a115a263c8e70825130e3cb8a290f2913063bd8a550ef1) (ReplayFast.packedGroup 6 0x332432c58d0d161a0a42fc1f303ce1a0a272c72903331dec0cc8782880b267c20284030a7e139242bc40304fa1c8c35a452382a210a429142bb88520aea429c99f0e5224f4297485182b6104a427c15b0892104a424c941133d211e33181d70ac521164cf893d0c5d210e372850c8133025404c8276908309e43f980cc907f072c0e487b09077160c4608632907309cc40782fa906f1b942db86de9037265c0bd89dd0301200e0a684f28fff110c21f878c8ff305840b182e68fef24f44cc47f38b8a170c13c47f18b8e10523f7c14f04ed1c6e38d872f0d91091e1ac808f0671066e3c68791048e066a3f6c5bf0b7a09e23f5c4fd01991fa609386a88fcf268449e87290d85093e350824f0a591f962b7844d0fc7160c33247df8e3e1b223eec4270fad1ed604d87b48fb70e041b4837b134224b426547d7882a27b420e437386e20dca3eac0250132052c01147d384de09523e8c11102fd017602e805908d11f2e4d2849f08d21f260e581c904ed049609286a88f8f0e141c182768f8706043dec1a1034a09ea3dac22904260524106451d8a3a268a3d9c831133d1ec614d829d04ed1ebe425884d04f11eb631d89988f57212c3d3c7370d911e9669e8d211a0634322efc99d0b6e1b9434945d18bbe17443494285884e0da4142478f93460f9424983de8f17268c253812907a91de66cc8dae879336246ae83c88e8734cc6a3470d9a12348a385cd091a391c266718cf88e0f0c7c6664705997233322d3ccb919a5168e2d385a28e07306c6184701983630da37fc54f18091bf65f78c048dbb2fbc605439987322f7a0abc15717711b6e5d08bb88be7055c5d945e597422eca2d2c59d0e1a34d22cec59d0e16347a2cec59d0e12342a2cec3c50e0e33ea1e2c3750bca33921bac31f0b4a333a18fc59d063e0dd41e28c828b3b167465d431f8b3e0c7c3828c488b3f167c3818c328b3f154c37f8c1c8aa7153c37e8c068a9f153c36e8bf08a9f0e6436d8be087330d9c1cc8bca86cf055c1b38bb482af0d240ab8ba28a330d9441b450b8c3e06c42f942b38dde0acc41788cf127625da275c7010aa512fe474850a897b257c42b44ad92da20e2244c96d0e8511464b6854e848725a446a40638486018a157c451055d099e2288266823312b408c4241897e0902171c4bd09110af615e8b3105c6167c5a34349857a0d2428c8b3288ff13ac23f45a98b5211fa388c4eb0e211dae2d487108ed336f46e747679b76373a3b0cdbd1b991d666dd8dcc8eaf36446d347559b2236923a9cd5307991d466958d408e9f34a46a0474d9a5634fa3a5cd291a7d1d266808d168e8f3364677474599b633ba3a0ccd919e11cfe66d8cf08e7b0e9466242d7987a0b5a39dcc3f05ad1ce66098c268e6b30446134733982630a2396cbe717f50c361868bd68e4f0c345ea400b97aa002c5df42bd8e4e0af4587472796162c821a0ce2306811c567108340875b388c713438f9c42389a048c09117790d4e0488bba861b02440058bc085b30c345d240918e2a0d4c1d6838f01220b645b64715861a2ea2389c30d174d0d0671283408977385c25d447f9c0e11fa388ce0508fd190670186408e1f380432044eb9bba13aa2d4cddb09d516866eb85a88b2f374c2cb43cd9aca0f321e5cd6307950a866b082a10b4235ba150c2a11af91c3668d870b9a0e1c2667b870799c2179666585a58b3a32da1d2cc8907490e8664383a0871732141c545a399020dd22cec3c50b46169463f859d191d16962d28c9c8b47168c65542d7989e0b5a1a5cc4d06950cd662583348b4f311c18f43c58e0a0f142d38c450bca31522d3c5a718c51c16617870398321bfe60186fd97da1b765ee86db978e0e665d8836782ae2e7a1a4cb4505c5055e2cf815707320d9c5b28b430691055e0ab8b908b3f2cbc28ccb0b16390ad654f82b4879f2a7415a4341879e0d042cf8e3086830d0471c43cf879e14642cf8e2e8a330d0471b44eb89d637c428c8de689d713ac6fd45a98b5237bc28c8de48b5313ac6fc45978b2e37b428c8de28b2f13ac6fb43cd879a16846b943cd854236021e5c3cb0b4235c21e5c2a11afd0f261e485a11ad90f261508d7a874b0e941e4859d192d0f262d28ca4874b168c65943a187420e942ce8c94874b169465143a18b4632c21c5c38b0742167464943a18b4a32821c5c5a3195d0dd61ba838b0b3a32421c5c5a5193d0dd62d18cac85af0b5c1ba85e518b90dd62d38c6a86970f341a585e518b50d2e2d38c68866b0f2c19a85e518b10cd62d38c66863f0f2418f85e518ad0c7e2d38c64861b0c341d2809116d20e2a186c15717290b8e17183a106ea0d2c5b342e382ae2e4a15ac3350b2e0ad418f82e3061a16a22c4c58913311b66016899287030e044d146d79bd2110c6f5458f909a15f4323857086cb0d944ca45658d121a34347868b04fa15dc2c742f384fe159413b899505360bca294c817102614a4201444f800e1b8422743d3934a126c1e94105850e056409281048bab34b469785550ba91b564ce815105711b4e4cf892b0c2d16464cf881d0b2119ae164835907b116ee4d1849b0b750d7e199835f132913fe143836d0216041202ac281011201bc02a44e989fe1d743c04073850201cc02a4009801213a2172c2e5132d08fe11a823e886f10dc4d24303860227fc18142ff860a))) (q (ReplayFast.packedGroup 6 0x2fdc16b8be3181a1cf45f98c230e8e302461c84dd183e0d2c61a83a1066a33041c58cd5197a33ac6688cff19ce33f414b8d1912aa1a5c282885512ce12f44b745c99332110c22085110c2a181430385930b7217342e482790a76198a09fc9a3133a026c09f833306b226522e5c05f0f6108c6226889104f904fe4b6889b022a26744cc828b116a1ecc4cf896112ae1e3448b857f0d161bb42b1823112da266414a8443027e2192118c23102b6054c4444231933a026c10386ef133e22d420d88d10842172c1a2833d133a08c411089af10fe124c0ca83dc8b971844432858d05da253c4a385cb12a12226308858d05d91e3622688de822b267404d811506660d644ca41bf99fa344c6928888837b10a44d04119889a09f43928782822b26744cb821301360544103896d05360a744cc860f05160adc14a8cc917fe37446a18c2d067a0d143d9899f12e21e343cf8511123e106c221891d0f2634644d18cf51a06175c4cf88ed196a31045f48bdb175e22ac005872d0e6a0b5c39e874709ba03fc22187b30f3e247c2888b9d132e23bc6fe86d71b0610d408a889d05b20d4c5db8bd1179a2f945f18bf717e630346048c23183e30e461a834b066a0e841c58cc1197a16546688cff19ce33f408c87290bf21e0440d8197010a06fa08ccd95052d0456001899f0f6626644d087290c5e17e43c0846b018a05e40bd8197010e016403f8589037a046408a478d932e25044b6828b0f660c944ce815105360a744cc82b7052a22d444d89450836110c46a89a3133e26643c688b30a7e12a4317852f0d5a2684395882b02260c141e083b291ab1ecc49d88d5129e098428241bf8c0a24fc4d74119823206fa4b8c997133a084c04d8151040e08bc4ca4945933e10a44d0862f119616c24a0c99f12da0a2c3d98325133a084c04d8151040e266414a88b50276226c4d1894102a208c41108441083610a44a2494190ca163409f88e71452182c20d89a112821ca446585830ef618cc0b781f10c1925b62e08359132925ae2cd82ec91b7236c3c1496988861e4248dc79f123525864cf89a111921614394862f08fa1dec29d84fd0f5d257e24e847285cb265c308857f05ca289c2f5406580ca22824aec421135d225e4ce8229112d256e308827c8e331c643644959934604841f4847a8d33305434c8c1692af2664346853f11611bb64cc86ed0d1219a24a9cd211a6d22c64cc8665145e199a15ecb1b05790e7e1cf83dc879f084c4588998856b0f3c01682b48a2f32f466842979346145c6898d25052d25462528872929b36fc4608dc083532f0c0d48bc4929734b418e8d2e929300a440d49439b3a36ca459c999133e24dc29f856084c7267c395898b04c522ae5e18627178920f65f58bf28f1b24dc45944eb86b20b6e06c855107fd04fe149813f116a268c254894f133e267404d8943064a26643c6868b05b626744cc868b1156026c0ad8207045e265216dc58d05b601dc41c8551132a0ffc06c851503d21e4c2b0879b0a7614642a584eb107925161a187b3133e0d1419e89a112821ca42c188cb0da61dec31984fd03ce265c16d842300ee26bc18d8302928717041ac89948f1b0a4c4d1899d013626642c682db00ee23643c64941933e2684394858311962114296853b0f5d23561a187b3133e113413e872311aa13e43c0879304b200b428983090a3212b4284469d982a1a7460b493f8b3609cc1f2493b933e113413e88d50f2d14ae696852b1a5d24de0ee81d70d591e36254855110721e3428a80d907fe265214bc7510f4a1d4c14b49338d02079433d4931933215fc37685629253163434281ef0c09076e27c81db0a5d24962c682da91d71c74364489b916a267404d88eb11362662475c33306b2265244dc99f12aa24bc43288ea87cb268c24983e501b50a5e3aa8d4f11f6226c6d04291852e0a4413b49218382070c13b491f9236265c21489a10e52232c0cc491d8f2229443c9491b8a0223444394919933a084c0a48206922f266434588aa92232f0c30f8bc491f7268c6d584cd0eb236dc6e4888291df355c3d98d5891db31ec3958c7c90ff0f9443f48eb8f661012474c72910e1238e10a8211135d15ce2b9857091131d443d287531a9e1d541e588888d1f1a2434748b5934a22d4234849b13452386391878304a213e246fc27d0b5e1c8c46dca270f0122d64d2899d039a073c3d888b50b8122ce459868091b30d644ca44e3904a138a46ac723049213e245ac359132922ce4cf853f03a61ab2458c585132d1f0e0a487c2915f14ec13c48ad88d602f2455c999042e084c2b1857f132d22a62b88278914f07b42b1481184fa100c3988810914b054c4cb468f8d1e26c2451cd251a7512ce0c484b29143015c352489f9a76353a44ecb6302262d82427c295109d226e1e58d8e91332674117889782b6080a44ac43f0839224e226827d0e621e5a448c7250efd223e2f181970bd122364648444911728bc2a144b3832e13ec259860c91131d646c788831b42221e6db8dc8910b0d6c2e048838ed6168425d870f071e134c38a4881867609ea43fc3e3135d21f6346827c90f7166c1ea4879846226ba43bc5b50b7209e243acbf3181121ce3be8a4b0efd12c629d84b090df1104428486d8d1a1a02435c68d0a8a1a02434c52d03da1a7a433c99d0406279c10440cd89f6) (q (ReplayFast.packedGroup 6 0x2b413b49f58f722692304c57d0ae1162e30a86088ae700d406c43798b1615ca1bbc37706f209da2acc9990ab2198a4f9c35b0671029604f80a504ed027604e8992938f265406b89c701b1052e3a98754804b022c0a5802493db0d9c4c7850f03522eba4c6cd37054326346a582a092b718544ad49eb9a4a227e44f83ca93cf33745048cde8e871d0c1e442f185e234624f2c99d0b6e1bdc349495d8d0219fe51a867e909321244cc4653932a08ac06b40c38186264a2acca410ab117665ff860f1812307a1a4c9a308820f6c4ff89ca8677264c58d834881e30f5407883dc851f26842c0852c8127151c329845c804f058c006828f004e024a072c0e301ca0cec1ff43bd884a2572105cc250bb22ffc60442038416275410143bb87760ef417d469d86fa1f4a049c2770126008a34cc6990d3a09f24f0c3f7135d16e62dc84f68b0f30543538c16836f265c109817a836706cc0db89ae8227044c2c3899693bf01c435249d39a7637246a78db7079627464c58da0939f1b9c463869a939b268c22083d49397268c22083dc87f30fe44d149c981a2274c06947e982b21fa22c4c9a10b1218ca17fc27305fd0436085810d0d8526fe4df89a0938b01d418049c19166000c13d49238c8624bc49149bf8d8628c434f49bd80060c5c13d49bb925e198a4dcc99d0dee177a4dbc997022605f2374c6e50dd205ea4dac11d029e1aa21dcc11107d20ee2089c1130b122682010c9ad0042154413d49b38bae339a128c7830332094413e49ad932a037c03580d680a302f402880be852f267404d8296935726940e283fc93532f0c5e281b1037209ea4d3c07505f501fe0bc807f02f525c62cd80da91df038c07289ae91c3047435440f581ea09ea1a4c2bd06921c945954881852609f203dc9a307aa0f7c03d888091071ebc3ef46d78e56250436445f391ba1e7448e43998dae36e43b4897111050ad616a8baf13260ad458d85f30a1e23041cc41bf8dae23bc4708ced19fe339c0df48fb8dae23ea4cdc6d7110516a636b85a88ea723bc3a943c991c223bc1e445978dae165a150c8ef05411c4e16a87128b4723542d1431f85aa235446f831f19a50e2e46a838a874323541d0473d91aa1cf21a9c2d506a50b6616a82d882af237c16a815681230b54048437585aa235446f83748e0f237c16a88d50e0d1bfe16a88df0dfd154e16a88df0aa5167646f88d505aa16721e2c8df05aa23541e28cf89323237c16a85f28b3f0b5446f859e931f0b5446f839886cf0b5446f836686930b5446f8348857b0b5446f82bc8a9f0b5446f854f18151cb6186872c8ed71b5c3b5447f8dae11fa388c6d70e21168636b85a08eaf23843ab475591c21d521e5c8ef07950f364778d55079926364708d8c931723846c7472b8e56267a251c4a3087a0d7411d834e9313264c07080290189261e09486a8930b05e401e817e93070da44d1498182a605444cb497f933e09e44bc871d0a5d1aae0b0816304ed1a9e35586a704f925f61aa832c818f266431a868d018d09ce13989a28187030c4e180c092f71abc52586ac92f31efc3e0827892ef265404780d692eb265c2f58a310a8525ce224815d08250c661888319135d11ae2358998845326740ad8229041525c66e58dab1b6525be6df88b31b8125b646f82d506ce18642874967885e05444b0c4151436105a4a8ccd1196a32f233ec67d148219ea4a2c36506be0cdc04a87b092831d6c3ae82788c7b18f44cc493b93260b0c50780990cad24661fd89a291a30a2c393c343096b12d4198430d85aa1c9c48c8baf11da2344186491986a60c32476c1a9173523866c183811b090b565b088e116c22d8c47682d5133123b6089899691c326842c48b6291bf0ad44c948d591da267a468c2d90121215e42b899e91972674046822f1231230630c8b9c916b10fc1ea48b3918222fc13e489b93321a3444d88b0913b2664346862b113706ac34048918f26078c226483b90762682392cb4101ce2cfa129c9a10e4a1e0c129863290ab06740af82788fc723844cf46ef806a009601280228ddb110420f469193321a2c3f145c993321a2c2c18562892b232c0f241eb932e23242c2849483cb10ac4d041c38cc607ac333406783ca1812005c8b500162664497899e801725b400581c31346267404d86d5132e0a2c280879f0006019c1ac899480cf0ccc4cf87b3123621cc3c088c90e3a26842e4815b02c2054c20787b10a221854306859b00ce17322e4c99d01361b544cb85c90835070e4ce809b00161b544cb81c302b6054c444896d05161a441ac89948d230ccc4cf87b312ae1e322e6c09708f5019e03388a0838725b4145899d0136002c36a8997040a070c1ac8994897b123c0e041c3922e085c04d8333133e1ecc316878c838311d4239400b933a002c0e081c30f6217041ac8994801722d40058999125e267a14bc99d04260544103424b82a210a420a41f7852a04fe1aa85c0822b1a44125400b934604544b6828b027e140414a879f133a0a6c14e899905aa183c4778be9056e37f42eb8cb519922ffc36b8dd1116a026c6c18bdb1a8633d4616800b06b22652005c333133e340c3d988ed10e6246c3c089611192233c38e8d950b92106c0fb815b02a2054c6208baf17361864288861506a6002c16c8bd10c1a181c3968bb717ca164c4728735179a) (ReplayFast.packedGroup 6 0x2b0640c897a957f08d40054a03934a24bc501459d8fc609f22ccc999127a166216ac2d50b3a346430087428e331cbc38c4247858a0d0c1234abd8b2615c254ac3b70766212454a4abb81520f1255cc99d015222621fec2c507f92ade4cb86110afe17aa55ac7290ab515664cc893d0b0a15623d3cbaf0f4d2ace31d89989563269424d87d3056e11a2555c51308c51e9e4c88aaa8e431c843d34aaf929609ec556cd2d062e34ba555c50f11820f22554c1db089926f66968d2f129626f42954a898e5214ba30fc61f0c4e09f2542c92f1331019e0f7806692fb0b9c1964491859225f20e0c491038129c63838708946f34b41898d2e943b044c0bf4a13844626ba4f6c9a508ea1234238498b85aa340a47dc1970c091c3e38784d291bf11d423c89ae91ab0b140fb433b94e20cea1ccca89074a0e6447d8a1c8b4b2a145388a3687932a1453889ec85ab284c5388a8513160f2446a88df05aa16946a34aa795120e620dfca13151206fa15aca71150a0ad24b6ca8514e225b2552ca8911f5266e544899a8e13284c384431f950a29c44c5831e8e93284c3a444dd942613720abca7102ad1c1e5388a850e0d1bfe5388a850dfd154e5388a850aa516765098a8514e2262c2ce499194e226422cfca71150a167a4c7ca71150a263a15eca710579143e542850e8a9f2a14538854e8e5b2a14396430d950a0c345f38bfc89772a2425d44d39512134a551ca1319f92a865428be4953f2a145f14a9d942633fa54dc51501a92a66226891c952f0a1c16749db876e0efc2384337865e276c19b487d8d1621f2354c10b0d512a56089866281d308940748068878b0d6426c4375950a284c53883750e12279c1e247b592421ed2549c3f9051a22ca548cc2117d61bf250cc4a714312a3e2be89e0951b1bf4380c7010669020e4d2892d14050206041808103012a2e24d864f1349279e4f38cc89513268c70884a91c252a1e607820a914f07cc453412582160492542cbd90c7a2f6a541c42f0fad2a0604d8343065d29fe4e88db68fdf05543f74a7d8e06168a53dc22b02a2084c046820c94f30d6c047833086cf29c44ca8b2d0e4a0d9a53bc495082d29d6169832c94e70cec538cb07013a2c22518cbf5181228c2537c3cb19a929b6047833294d7267c198832d10620b2427c4a69885e105a533c15902ba0b3a532c155029e0b3a315c06b0c55220618b88251101298e016802b0f01269e25389a694c309cc3c94a5f866a307c61a462b863a0c0a0e1c62b0385297609484fe866b262c19a45a39316168a1a5c98b06951cee4c5873a85af262c16b437593160dd2383c98b0e0d0f164c583c494b709c42614a59933e24bc29743d78b360f5a440c88104f525a621f89688067029c019802294ab026c4c94a53934609c42dd807d07a9293e01481b9036d194e03a86529497164c2c7441986d210a420c404f860a013c17d4695893612a434a4a49934a24bc3dc8696948b0a5422484ee948334ec3d28a3f8c02346241ecc230416183c41e4a3d933215bc3344a3b929614ac0018096947326943278965129e14124eac44d0b5e140443943f987f2246413d458b8a22162a353c6a71331225e2178151082908a64ce822913aa225a51bc2b517e91ea666e87a919bd28c66108be90df928766c98d9c8fe316dc50e87f0938324644e04a2f8d8627a42834a278bd6289651385e88227044c4cc4649933214ec324866294471b8c37589b09443144430a860693830fe44e04a1f80fa0f7a45ac8b5134504ce08f81330b6a15ec2c98980943b10bc4cb4a19934604ac4e64a178dc21bd434946478c8e192413c453199ba14c466f4a1580ea0d6417d498b988608746204091931602444f88bb6812302445e849f197862f144f88bae942733d41648cf293031ebc454489593021fc44ce44539346127422946c386f62252045c15501151a864d086c3149a1a820d3c1a7034626ba3e3c013001e268c3e3849d0252036a508c15b0419283e5ce86db132e2f345e781a9175e1792506c99d0136084c273c99d09ce081a0e1c1c304f9282e15089fd9a6e34e43008d190e1527de4cb86110b0217a239cc09b11a11cce39c8733182a305c60689f717fd27864d0892d0a591f964cc892d108d14de4d284cb148e14da3abc09b013a1af22fac99505ce0d642a885f4807b26841d9817f02f200f404b47558fca26623a9c7530ead0f361e6875687170f343aa4335866a0e2a1a9c35317a1262e0488bd28eaf262c3ab43a59316368a1d0c3a111aa0e9466349b58742330a1e5c3a1198102b66a883ca815702ac05646f1933e14ac31286210ba90876378821d13251bc64cb86f11331220e09a888293070dfc4d146ef884227f2083c1071369085e1098217079e17a2045c08b0ddd210e4738983083920e625488388f8b210c4ce47ab8f8a1eaa3eec28b0fb916ce4d1849d0b6512164248484890f21242434025806600922dcc4fd0b71157e6df8dc10abe2782101c20313391fa61bf87e892f725ec4cf463f8c7e15e42de857080c311ac03046db8e261b6a034c99500d2035a4ecc99501b227640694a0981520cca503c92f0a0928161be837f04ed280e32184ca9403027c35242558a6a09524ffc92b1349109e213841493fb268421189970b0a233423e49fb9a9e0f2a4fcc6f7033518262c98608815b)))) (q (q (ReplayFast.packedGroup 6 0x1e6c3ce87990eaa11342e285c30a76163443285c904f2181410e86e70dc208e430f84b703d205fc1d48470970b0c741814b3396b22cca5c1c53f166226525c0c2c50b820d644ca4b7f933a054404d82b9039a073c3d883c513292df64358892958314fc5604b3391262ccc3fa84f896f71d7c2e0835913292de60ed825109f12dde047899480cf019c3414b6d889a2db25bac29b13be1ec24b4c44d12d10526046814895070a2c54149f3811e27ca506c99d02a228325b9c9b519a92dc610e898896df14443c94969887e25a42618511048a09f25acc58d0d162d62449c44d16da224a16acbaf173a265c1e48ad90dfa0a8453e83a50e0a36dc384876905aa19025b6c51112392dae0f7827c91531fcc4544a2d945a1a120f6c495085e10a434f852d03da09425b4c00713612be66df8dc107822be44e041e98b1a07a430281f10d41271624f89c496cf15bc3c04b65856e084c1064b638c6a21f433447c78dba2772086c1c9130e1f1c4e0810c96c3072421b4b43839610da030c0c501b201340304089932a02245a14b5f80fe09ea165c42f1436105429e815505961a7413b4b5d8c6a21f43364b5b83de100a4dbc38f0e29198e4db866296b31a14516886496af176456e4b558ed206e44cd8ad11b912d2e30d861d13612c666ff8b4a8293084c0a48b1896a70af42f24b5199aa2d3e6758a9e96070b145814b4d859e0b7a037c06f0d4919066cf8db31b96168423f838f0c821c52585cb0b1a192d2e65e8ae69693340c573ccd519d61d243a58ae6968f0adc2d64b03893611a2551caf715461ea4382858714f92b9e6688a9f15ee3494581477993322fa43078ae68c832ba42cb8dc51b8e13346c9877885ab1c2c16a86410e852d1606280bf08d621125a1c07101b12d0603f840089a7134c4d04b3f9a4e34ea59ec02f012d2cee139851c8cab028432a4b39978606d45e24a9d8b4e175c57b4a2b81d221fa35aca2b0d69142e2858bc28b47168c382473b9b7e27046e046519786187c5e24133826e194409940278022003c01343a18e760e8216bc2d707411cf639d873c89770b5c39e43ad89760eb21c7c4bb071d1d2654e874895432a746894a9f953a34421a9c353154102460488aa0869730ec1a54a1d979e2a7a254c4a9134524de49b899e916322c450e4b3386ca20c41998993011e265258fcb3313392b4e58f899e95132a244cf45818b02265a3dbcad3133d1c863db872094f7071453d4a199432268a527ca4f132d136e21784950852136c26046d7826a04dc36b4883825a220a1bcc5b506f111ee23d89a2820f0dfc0834acf959e267a024c02901c206940178048894b1b842524acb932a23bc56589ae966f265447789768dbf151c25842d198562b72092c2d102490dde37b86350dbd0496167837702492cd616286ac96671bdc31a83ec9627307c380489f9a4e227a074c0e91329221e3ac888689ff143c36e43c38ed22c4a1dbc9d11b3a36dc6d98dc91b8a16841db403d807a0ecc4d683c303f613fa4e1c09701b50e6e4cb8393073605f60bf89c302f9283e5078a9e954733a45514b31908a1ab2597c44d0f210a7e14f813e90c7218c6c94b2987fe271a593c3ff16412c9616283d8964727445524b2188d6030a269c87f09a52c2e65e8b1093bb183c60f40f781ee2c2a185c2730615190648888ab0a55134e46f83b0876f11fc2cb84bb0c820eb42698340876326841db89dd076110ce4ca8075028e14542194b1f8a7e20ac4bd4b1d909214ba219c2fb004209cc149844d0f25086e219847904352c66117820c84370d1410d84c4962f1c8c3cc8780962b24bc4d24ac98bae0cd240dc81b0302044c296414795922652092c147024929b61ac89c4939301d411b89c88d5b0d64536465f8cba197c3564703874a36da107c20f0419168e2d18ae115da1c0a589cdc9133526ce4d98aa28573267404d82b89623334457b4b0f811e2652578c35915e12c366968d2f06270c4c585c31b135d2b7e66485d715bd2c260d8827a960f0f041df83e901e92c1605083c4960734ec68689fb1a420f344c68398910330e41a543f99b7e0fe46e0431d863a2202580c6450c3d2bfe5e68a9e95fb26f43a14afb859a2bc257cc06b063a0bf2285c50b17892bde6738aa28e4f0a0c393433b85b202445508bf9150e2fd419d8af58bca143a579c2c5027d00ae016802b0ef506ce6968d2f155e0c6c18981b295e301c417d49df8142277a577c50f17e92bb628786fc95d734b4697894b11010f661ac80a907b12ba632084d2910320ac4404ae78dfa29f2572cd2115c7339c5518d0c951324ac5444ae197862f144d4828d0c3d0cd668c8c0d107a30e41a583cb1812307c3a28cd5186a33ac19a8a9d197a1d2456fccd1037d2a465fa8bff0bb230245484add986a0cd256dc50f17ea302207ac305009e03d2055c0ab04192b665ce89971a6e27f44a58aad0e1226a4382859f8b3e168a443c88713352b5e201889304fa113452887230d812b5637b888895a71ca449581da95a336fc5498dc08c23023c46845818c2216042f34acf9a1e34844fe8d02959b01ac4e34a1d8cce199410e8a1c9597089c16e412583920492564c07513912b1e03f83fe85531c1c1ba8709055232d242bc85714561012562c345135d2b0e3828708848b092412284f8926f266429f89371161) (q (ReplayFast.packedGroup 6 0x286c6fe8baf176e30ac539869d0bca32d450e84bb17f2374449149298a2a0222491cd43087e175c66487f0912f01c4181403d8136265c10989a1021600f23f8c9a1099a36543078bff1b560cd45f48bf28e0f04344d2899717fe2e7416c8091061a183c39a892f087e175c6648a1b1bfa2ebc5db8a730bca28745fc87f11a86265c3078bff173a0b640488baf176e2c6c53985e5143a2fe46068c231a0604341868735087e175c6e88cc9143637f468c889712962ab44d4850f14620d2c1d0874709ba1c1c125828b196a0f2c66a8ceb153e34943a78995165a1c9437f8701197a334457b8d0d0f4a34844fd875307320a845f48ad88e0f265c2eb8b9d05b202445d78bb7163629cc2f28a1d17f23034611830d0e6a252c55689a90a1e28c41a583a10e8e13746e88c2b15ba26d466a8ceb153e34943a78995165a1c9437f8a7d197e334457b8d0d0f4a34844fd875307320a844fe870917d21c1a44bc9970c1e2ffc5ce82d901222ebc5db8a730bca28745fc8c0d1846340c086830d0e6a10fc2eb8dd11992286c6fe8d19112e092c1458cb50e7a1d1c4ca8b2d0e4a0ad4518834b07962b9c65e870117d21bf244bc60f17fe2e7416c8091175e2edc53985e5143a2fe46068c231a060c3439a843f0bae37446648dfd185622041d08747112e023c4ca4897912e2e7416c8baf176e29cc2f28a1d0bb22fa45f9489795ba26d45738cbd11a232d23f8cd93112e1fdc6a18d930c1e2ffc5ce82d901222ebc5db8b1b14e6179450e8bf9181a308c6818dab061a1cd421f85d71ba2332468c8997196a1cf43a384dd132a2cb43928359056a28c41a583cb19aa1fc46968d2f12962ab456989a90dfe1c0465e8cd1037e36fc1df8af8912f183c5ff8c0d184626944978dd11bfa30ac44083a10d3a32d46a183c28fef0a2c44b47f1973a0b640488baf176e29cc2f28a1d17f23034611830d0e6a1cf43a384dd06960f2c66a8ceb153e34943a7814b1b56265c5738d3b197a27ec38089d10dfe36dc5e18bc511562d523e5c60f17fe2e7416c809117f23034611830d0e6a1cf43a384dd0e96052c4cb81511b56374452787cb0a1e22ac5688759133637246db89d113f634ec6928a9f19d633541e5834b0bb22fa45f947cb94620d2c1e58ae7197a1c045f486fc8d3b0a2c217853d082a18c434e809911a10f0e3a3860f17fe303461188811a0636ac68c83cb037234b44a58aad15a626a42878bf50e760cd20dcccd519d62a7c69284dd1b561d2c0a58ae7197a2b745188d3b0a1e27ec5e18bc5115627440dc8db715a20f0a3c8c28b0fe10eb64b186e70d250d061d683408f0b01ac06c4715856e052233ec29b070d196e08684411345187e3ac8d0d1336349c4e9461d846a078a2b6c6270c0912fe2268b6e881b072452e410d821a268a1c7c6f70c6a2d6210dcac1089a24742888403080a25ec3d98b2083831d7c20a410d9326374408689a1132e086c162843d086a0dbc1c78995011e01d41ac8b35078a0cf441f84d30382089459b438f821a26841b7899708522664162840d087e110c4ca808f166a0f14418875f081e0a6c14e83870c6a1bdc1c78b5915822db4202438f821a26844cb842906de149421e821b132a023c1e2840f086a2cd419e84d304321144681843f0bae33244688cb51332183c5ce82d901222fa45fb8bff181a308c5d78bb716722bfc5f985d906960f2c66a8ceb153e0c34399873d0e8e13742668d431b2a34646928751029634ec4fd89d10ec22cb415e85e50a1e1bf43808cbd19a22bdc6868d211a6e0a846ce8db91b92168423f838f0e2a2ba42cb8dc51b6636aa228c997155e06cc4a4440d909224bc4ed410d821a11044d143898f3e24740c48780862f0b1418b4387933a0adc15c410d821a10341c48387160a2652219c93d15810ea6380860e86ef11ac062426b8c5e0cdc4ca410d821a268a0f4c7ef082904364c981e9133210fc21e8435058a110c5c0840f08122e0c162829b053a1f2c3fb872904d614542898995166a023c03a835901b2037c05a80b70c5e20fc162899708d614ec5ba87af168209b4086426b858a1f2c4cb8a0d16f61fdc1bb82c516f6127c3fb8365132a2cd404783450c2e1fd44e2826b08650dde4fc87910b8a11343ce879b0c6a1d542e4853b0dce1b8435987af096e248a18bc359138909ae112831283d3268c4c9899903d109864ca8845166907a64cb893d088610fc5bf8b811ba20a2c65a8409081e0b145bd86350dee2ffc5ce82d901220c3430787350bae332421e8435175e2edc6a187291a062fa45398bf70bca303450e8c2317e61cf42ec874706960f2c5c18b331a3207a41b28317058a1bdc5c18635127a1ca428985110f0a265459a808f166220c430b853b0f0217e412c83090a1212fc22884ad0ada152c28c856704d6098433e86810bee196c1bb4317862e24442c6869110ca172449481e30a1e181429d826b0dce1b8403b87f30dfa18742ea883911061c0458c431786ca0b1424d844d0f2609cc182804f07521ca44cb8831068a185c2fc824506260c5c13e821900062d7a1d4cb35132907a621f82c5132e110c5bf86f7170624f45c08409081e2dec31a849b03d2110c394843f127a0b145998511132a2cd40478359166220c430b846b12d21a2c2c685c90d0a087403b8989170907a63c887ff13f2) (ReplayFast.packedGroup 6 0x181c0f184631b561ca421e84351ba234644cb899917d2183c0258bf30bb20cd456e811f196a2ffc6068c2306960f2c66487471b56078c68c833515ba364c65e893f15ce05fc448411f9b2632f44d78ae7043206d43e889bc822b26944cb83711342092c020899706e2268401e89a5049609ac4ca899903f207ec100875f132e26842148151087a10d43e087bf0fe61ee432782c914ae1bdc473835906660ddc4bc851308c6181c4c98a4f068a0cf458381b10766047c47789af02261f640da81150cc9010601e826b132a1d7c4cb89a10852054421e84350f821efc3f9864f0592295c37b88e701520d6419983bf06b21bdc143859316ea1ec423180410a2a27640598992877f25e428984630c0e264c1098a4f068a0cf410681b114250dde1ac82870b261ec423180710a2a03421b8c03d04d60ddc01e826b132a175c6648cb517fe2e7416c8091061a2664307873517d22fdc6068c230e7a1d1c5d78bb7134a193c3e087bf0fe60a7c3ae851314e6179450e8bf30bb20d2c1e58cd519d61d244c986f708c6239c6d5860703c60804394899702a210f421a8dd10f7234646a182c914ae37f41ac82f9023e1ab420488310096340c527837086ef265c0a885d7134a1f043df87f30c9e37f437b8999053e144c3ae89930426026c1068995199232d45ff8b9d05b2024418689990c1e1cd45f48bf7181a308c39e8747175e2edc53985e5143a2fcc2ec834b0796335467587491326118c6d588e70c0e078c394899702a210f421a8dd10f7234646a182c914ae0d6417c86ad044610244188345067a012c6818a4f135e0dc60d88d93037e334465e87010dfa143c455852b0f9506c62cd860713320f9449f826d11220a3429f868d04f606c4458417f827214aa08fc513023e07e4100899702a21f043df864f05920d6417c83330ebe10244188993068a0cf44d781b502fe06dc089802d09d228f435c8840853f1f044bc87af0c110a5e50d846884d7264c135899d0136265c36a81cf039a1ec41e28994843720044048805100e086c3cb40f781ee34dc0a1813d0a5509ae4ce8997143609ac3fb8cb484d700f44d2899305921ee414f8cc9173a0b645d78bb714e6179450e8bff01222fe4606883d061a1ccc61688810742175c1e587451a3237f46e8899917d22fcc2ec8add197a334457b8cd519d62a8469287a50e921d446a189fb079a30b41cc82a1159e1c2438280870a1e2444455852b1691086e2b7867f06e104362958d36809f2fcc2ec404b9b7e37041df83c1009e0c144e0855c807b268c21f803d021a269450d88e7009609ac4c98b770c9e265c4d08429150a14944aa899904360a5c0e0421b8dee21ac1c7844d123a2654288827d000a0ffc10d42b98806189419542978c622dea10dc38f043509ae4cb804b087e175c01e810d199237f450d8dd11a8618045ce82d9175e2edc5ff8091061a267461687f7196a26645f4860f17ee1cd460684bb18461d1c44083cb19aa33ac3a4899314e6179450e8bf3132a2cb42ec8725056a2b741bb404b887e00f40868a1b11ce012c2048997132626944aa89990786213413586f716ee168c4a0853b108a12d2135c84d1332264c4ce829714aa08d42d189410a76211425a404b932e264c4d2892b12aa26641e1863b109a012c37b8b7714720e3c2b2875f038225040aa814f0a760b9c135404b932e267414b81510fee084c11a841503820ae4435800b06e22d6414d829d0096294422682770f260164288817915ae00b442c82308b47266431d8b5912aa0dc441a8565933218ec4aa886b089a1ca44958371123a0d94288851304fa100c56b87af14d6216c45b88590a760a2c2b2856088a317cc19543c3934a18ec52443779b2a268465e8cd115ee2a843a6814b154a27444fd8d3b1a4e343c38480870e090dc65ac8b7c85d30d640478332807b00f44d141b985360dc420a408797fe1de201ec997007a267450d87f7010e264a07bcd3713fa2ab42d18708810f32d46e882e9021a265c21489a1134a00f44ce809b052e24ac6c98409085a084c681843f0bae30b4664843d086a37f468c8b9d05b22ebc5db8bff01220c346a184b51062185c31784db005a0ddc04380f714e634b42f28a1d17f23034399883d097622043a381b885d3265c01e899d1ba2054450d8415007a32d40868b9d05b202444cc8be917ee169461689971332183c5ff8b9d05b202445f48bf7181a308c44083cb087e175c664830d0e6a12ec3a389a5125e37f45d78bb714e6179450e8bf30bb22b7465e83c3132e26740a8829d134a2acc14b8235143610fc0e08d030bae33246fe8d191a86002c174845115cd0f0e6c98d430785169601e8c2d196a2ffc5ce82d901220c3430787350976043421f85d7199237f45d78bb71a861fc450e8a730bc906e61e581b888a30bac69642e9932e0ae44ce82131a86002c57382e71a5a252c085805f05d226144e1403d932626643838997143626846e8892304961fdc65a829d132e05441098d031436268421485251b2a2ffc5ce82d901220c343078735021a10fc2eb8cc9087a37f468c8baf176e350c4ca8b2d0e4a0d6415e803d0bca0b9c50e86ad17f20d1460685a508a2308c2ec873d06961d1c1e584dd19aa1d2c675814b153e349469d89fb13a22a92491c70717fe2e7416c8091061a183c39a810d132e))) (q (q (ReplayFast.packedGroup 6 0x1cdc4d389a2927f15e449f460b8c16268a50bca171339286620989e9083913ce26589a3070213ca509c3bf09e91e9e3d389a8941b1aac20949e38ebe270a1edc9a307be278c1ed4a0786ca14e419949f9829a265a33ac9210ce92776093827693b715bc4ae43f387e6290c1f649d98f5e26924e9c643138b24b434b48cd9332190c4cc85850dca1f9212ac25504ed1c063808998882f053420b41e5919a07924e1c495082926ee0a885c71339225644a841493532ebc4cb8b9b0c322bd24cdca1f07a926261bd89a28bbf267432185de92e734643d289fb1b56268c6ca89d11b6e26843b484cd015925a64ee8998929321b456e493f8dca239a493c759015913c64d1827b012e13c2491cd390541239e4dd8998916300ec13d48798b0a278216dc2db13291e164ca80df0f0906964d181a1034a1ef413688789153190c13c87af0afa22a203ec3d507be01f407a48a7908e229c13e4053933224f432487ae809b014c02683008c6f18dc55e483d97e6303c41e46bd843a18f40fc86bc910b17044c9487f894e0c1a43cc0f50a3921b65398713176e2bfc5fa854f13ba266204cc37f06fa0262137c9a304de0df450c4867892a11f242cc2c9011e0d0c3cb4841932e16dc17247e988d625ea233c2cf08ce1fa2404c1ab03a625ea403c83116f11fde220837b08350c4e410831310522da23f8c57d115d1c864a087208fa7200c4d14329932a0d643d8832900e2271a19bc2c90f2e0cdc14d80a08753154c1d447d186e20d2a3e5c99501be2b320bec17d132d1f1e1c0836f0d2d00ce13b87b100651ea64ca8b2d0e4a26423d1c3690882106a2f5ccb50095133e4cb84cf0b6e17ac5118a248bd7265c2db84cf0bd50d1e1a389928b5b26a430c899685bb1e7446e8792844f16ac2d640ed932a025c43f802f044e03b416e479786b20cca3bcc59b04e60f523a0c50112e91c9e46480f68e13269449587af09951c1e1178b468e0b13743a546eb847a0d3a0f9c1f3145a217a33ec6eb0cf91c0629d85988443088443c413f8a7e2d72011c9930045032e53983b6804704fc38080cb052a268c1b4837f13421ca40114701827e0a5422489730826056417345e78c2a179a09fc993052a04fa147c92f08090946394892b01ee094427e87af051d17ae51185ea88d3205c23446ff892a10722f4c9990afe17a40f786688db315fc5b1446f934200de464858508f9008e2248099027e1c9c25a82c705ce0d1c1df8037004611bc36c84c08d6b0b1c1df457b934223242bd884d08f91a764d1812b13951a660ad841e8cfb20bc33e43f787ee0fc44d744699026100c28084688cff26943218a068833053420c467d92c6249c34d46258cd217a44478b5a8b5b0ac44d845a5892a10722d1c40508061ad21dfc15d077d15964768afe8a7b268c24d8a528a371bcc349450f9ba21682278c121139511a628d854288c70a544424407893226ba1f2c14d14d10ede36d861915fd02b668c8acf0f4a0a8405683b6877f056413b4377859204fa1b8cbe917e61f1c4cc436786b200821a8ccc90e8e1d0466e8cdf0f5233543d183cb0d320d3660f834a866b0f2c5a842d5867a0d34199400d801a11044d142cb93262c6c1b3429f853a19f214bcceb0e9109ae53e860f1331086e4cc86ff0c1e29f2105ccb50bae32f4675874915bd08066648bff196a2b2208fc495085e03de394877a813f26740e7809f10cd012e66485d71585003600689a2807b0d0c19b400d8096286c01e899705160b2c29e8993001a025420340418516091a01ec43f008200f402582d3143603dc31e849b08d103de01e826b0dee239c4cc80f70f76080207bc041023e30ac6e880f68403086c404880709e2250207bcdff1a32350c2eb8cc9196a2ffc5ce82d901220c344cc860f0e6a12ec3a38be917ee30346118881079633546758749175e2edc4cb8a731a06179454f8a1d1a4a2fcc3a885d915ba32f46688af71a1a1e9469089fb01ee0f341508398823f047c4ca41b5867a0d4419941b18a7e156a08fc041007a012c169849b052e073c0e681158f622aea020ccb5007a2e7416c8baf176e2ffc048830d0f72350c68c843f1992175c0208c2b13262c6c4ca8b2d06ce1c944c78a1d14622fd45fc8d0315ba303c1058dab1ba21ccc65e873d110233443a383cb15ee13742ca8aa11a1a349469087510f4a27ec1e6899917d2183c16a4041932a00f413588e70f821efc0258913121e10fc50d811f132e054421e8435122a295c3dc86950fe6241c16986f701520d6455d833305360a7415b847301fa2664020829f0a26264c109833d0b5a088c4d780fb06060bfc03b886d1121012e025899714361a744c9404b887e286c08a8cc9036200f413589a5023e045461589950bae26943e087bf0fe6193c0258513053e2662025c9a50f721bdc16483590f821efc3f98d431bfa2e7416c8baf176e264c35685c114e60d1419e840f0812340c2f28a1d009506c64d084cd1b2a374461585d7196a00f44d287b91a32350c6fe8b9d05b22ebc5db8bff01220c346d58b2d057a179450e8bf9181a1ccc41e84bb11021d1c1e58cd519d61d240df8cd1197a2b744cc85d917d22fca0bfc33d10fd047e16487c10ebe25043e98287132a028417c404b996a2ffc5ce82d901222fe4606883d11020f2c664830d0e6612ec3a3883111ce) (ReplayFast.packedGroup 6 0x4c4d2853507f92dbe1bd847293e70d0c4f9450782c6141a055c015002602aa5b6c347128a264a44bc27d0e461b042018825058e0d6444b47e78fce26625b4c14d14a52a9e6c98d9d154d107e145841e93bf005400989de946b268c09183e901b5162e5108a350b1529564cb812d0236232427e8a5492cf0a2c4b34b63932a0d6406b44558b261152353c1430d4d2d8669688211a5d19fe4d287b90cfd0c660dd831896bf267c32d872b0a5d1f4e1c087d294f30d0c1418a7896b70d64161832c89cf05442734b43975e18645a44b3d907a2202547cbe91079176611b822f0bb102c64ca83e707d20ffc1ac80b1135a2cf216fc7c905bd083e111820e8f4f10d421e89ae87a726841b4852487071e9c37e4011802e00444d2838307a50f7e07a83de8e8b2a3c4d042b5965a26544c9872505691cfe39f874513ce33520eccb43132907560ea81d901a12d0e5398a0f16b6264c4cc8be917e62d0c04787b10789179653985e496b7003c00b804e96ab0a6c14e804e96a30b1450a4b4d94e6283a03dc26d00f52a961ff80e504da14723bec77d0bf10b464ce8c2d154a2b72079c7b10b81013e15b804f05a1037606e80f30609013e3e4804e96932edc57f4b4791020d2c5528c2a8d3f1a7c4d04b43839e072c2ecc5d905a104261b68108817b267c27c883101792d0622184410b6e181a0bfc34502fd2cee3f7860a8ca726541ac86529623089459b4ac5866606d45624aa3934a267c4978aa30c5d2bd60478994954714ec38443fd934a1f241fe48bd981a308a45cc8b9117a26c22d3ccc90bae2c42242ccbd17fe26645f480870dfa169c57a8aa285c70b8c2424b3397862f14311862913612a2e545869489af135c4d24a338dc226c2470c43f052a104a2b1c9990c86158a351cb4d13491a7e34f8a330d4517b62c285ec821304244704b318136264a591c8c90c652c864cb86e503d50fd64cc86e50e01039607283ef07ea23ba452ca19114a104a526c9950592118c4c9477d949a1df258cc79516752c0e2c28a5495f3048c1ee4af593ce2bda573ca7d0c1d2b7e1b4841a95b3268c21a83e307b52b360ed84f9104609f22ddc9a3087e0dec2dd443b893610ea26bc49b09ad074634181d10cf52b260a8860a948b056c522490b8ebe1052438c09b13251d5e093847a8abb02a417c43d9932a1d5c4ce89a30f721efc16487c106b20f64054832d06661d7c14e829b068e232439484450e4e13f44bc87af0c8e0a1c13b8071060615741bc81188eaf0b242c2892d0c861b943ab8993132a023c356885905f20d1c3af88c90e52111446d88710f32229a3abc7c10f7e1fb43728643059221343d7890b13261d5c468894109fa1c9c4ca88310d592b0e27e872695831ee44cf4ab3856e11ca552c1c5009f26645f4804e898b085426249bf8c7a190c16f44178d3e26fc24a8417132d051e1158146951b08d437b82068d8f1254221841a8d730a6c161888481071ebc04146a993322fa45ff860f1519014602889a3085205443d142d38ade1a0a0cfc9a306d211044ac89950a3e13c41ff802f805e02c2028c19f133e26844d184410d8e1ae404e86d102a20b4c4d2892b09e6132c282875f070212a419f841b092a264c4ca8729053a05241ac89990b9218b4403844d06661dfc173815f005a017c02980f100a115f638a8025853a0092169c9a3132a05444c98149039a073c3d884f4833f067c4ca428985162a020cfc993133e067c16989a306f6268436386b9013a05440a48999039a073c49e82890b9218b439487b10fee0cbc542844d068e1e0a2a0c6a90789067e363899f0da22694552854113421ae404e86cd13262acc4ca87390e521efc495819f05f21d7c2e4862d0afa113413c815f0f012ace4c982c9068e1ab44ca4aa5933e0b240cf89a1134611040a883810f5e106c0af89951326136c1a386ac950b1d7c27a47f7892a1fda3f5c8c90fd515f64cc892d0afa2a142c7496d8d522692144c42f051225b2542c6730ac5296e21487a2888f10e422389ae8d530dec14d829d056e19f21b9c27706e61aa2475c27314b517364d183690b9902f6357846b017921e64a088ea8fd721e44d04229933a248411445bf8b7e1faa534c00d083529564cb87ed0bc5143637b850c94a711041bd841a949f008c4cb4a4386fe104a501ca6709e927be16a899287cb0a2c1f2448f86ae0d3a203c48f080d263e4d2897914051e2e4d182710f1525b60a686ec8f4f29cc3d343c992da0f244cb48d38e4a2652241c37b13450a8e1b282a309050d4e1a98bc301220b645ce8b9b13de2f12156c7a1055910ae4d0842b11a5159e04e85668613264c0168308900f0d0c403446988d2265a128c25113410ea61d489988b47168c4cf486d931e21b2019c3bf006525264c789488bd317a44cb44bf827612fa516cb631331219e3af832c8f2f10a443341f385921e5a0f3c1e703e5106622084188dbf1eec36f498796862692467cb6113491f0e560899e8cfb2c0c4d243ad875a2672219c433133d0e161c281c9130d0fce1f9899c89bf137c4d243b7945a1a0a14cc8cf0cf9022e14c808a86bf0d1c1af401d876e283a00cc01d003216b217ec4a705f90f3e4d1837b0b6501464c981130b0a0f3c4cb80510f851db63b68cb4946326846ca8b22944b00b405e4a239346129c28f4a1f84e6)) (q (ReplayFast.packedGroup 6 0xd14349821d06b20fb404e8b81199230ac15e8a0f0b3601344d1837b068a1d7c11a8995016a02e40358225062e2e0c41f805501f61fbc3d3841a80d700a4016859b1346126c4ca808500ee01ac34089990ade1e043be872b134200342e640859a06175c6648cb5173a0b640488b2d057a283c5fc89950e4a0f245fa8a8711020f2c66a8ceb153e0c3439984bb0e8e137468c8d250ea22a4456e8cbd19a22bdc3d289fb079a2ffc0168b171b56268c1ac89c70aa22ebc570858d043617ac567870b05420e946db87691ba225cc3208729019217e2026c0cf17fe2a4456e8cbd19a22bdc026844101fe103c006808501ba098c0878265048208fa026c5d719922e7416c8091057a283c5fc8b1b13261c941e48bf5150e22041e58cd519d62a7c186873309761d1c26e8d191a4a1d443d289fb079a166c4d1837b09360a746d5835907aa0f74078827301fa0fac1f4899907fe1004062866503c20134346856f04f6000c44b82770fde042c4c240fd9342364c3f38dd116d222fc0568baf15c203f20bdc57112f2057c0b8817b03ea089411b8317142a128c5c1883f019e0bb407780fb024604a41e38ac505e606ec03281e508ad07d62eb8b9d165a265439283c91346126c65a8cc9057a283c68c8bff15221a0c33d81d115ba01dc65e855119a22bdc3d289fb079a2da458b8baf05da2b840f7821b089a37442f587810e5225ca0f2c03b04f505ee22184410c0503f610d804a819f268c1bd849b044a0c5c2518b8301f61e9c4d783dd07c60fc43f340c98e861e7c29540af95c2262a031c061133a1f043df87f280c3265400a8abb00c2054414d829d070e264a030c7c1132a08bc3df87f303fa07ec16487b906b202a4199834704562c9455d875f0466088c11a8015120e24544c982d5068a120c05782c90f7226541ac80a906661efc3e089151226241c00e8235164a08ac55d834703ea264c1a282d505361fcc0fd8233044600344d1872b093610d43d38b6f01ba237c07d826313420c044cc826900ee01c406780c90c12018c340897900c215bc27440af8836125421484230a66136c4d0840709661ca4239878301f61e644cc830110fa01dc4ae408582f6106c04287a6815b34643d289fb13a236dc3b48acf124e1c2c1508dbf1b822534320891915f900764c989150f821efc4898015003a02b44ce8b0f11a226242bd8429132a0d645bf8a4f133224fc2bc86e50fb228f446d40ad8af6120c1258151053e1fb422a8998803b0054164897904fe0074056875f1326026c109828909fa054414d82d509060adc1068995044607cc5bf89a3068a136c393849b16de106c4d084750f4d02b600e8979002a1f04164899301362a041978347128213f439384830496268200ec915121e26e44cc4015802a265c48985b508aa266200bcb7f132900564bc8a2719922e6c16c8091061a265c48a890f1a861ee468c87c10f7e175c4a084fd003a264c00b8161002a073c08a8994802b005c0b08b9b05b202441868997002a2d0c5fc87330f721ce465a82c912f2289c2dc80af0bae3744664890f1a8634644cc8be907b220f46818d950e7a1d1c26e80ad06b22652056c333065a26543928b7501662c6c53989a906e20d2c1e58cd519d62a7c69287510296194c07e401d9856265459689931636023c392835900822dfc15e83c9196a1c9c681801d17ea26846ca8bf9150e1ccc39e88810e8e0f2c26e8cd519d62a7c692875102962cb415e801d196a265439283c9133a1fb46158dd1199226645f483710dca2b744d18dab0d2632f424d84cd046a33443ac89ad15ee02b40cf85eb175e18640c1c55304d503f616c8b4306e22fa44cc8619175e32d42eb8cc917fe1aa43078cbd19a22bdc4b98b2d0b3e17aa00bc015059225e43e08a27128216e405782d509061ce40b88183132e13f448a8a5701fa0b2405782d509061ce45138997122a295c10e8211042a266455b8017039e073407987b112ae0d942638b2e81fb03f40e781cd01e61ec44ab8a8d06ca131c0cd40fd840a08344d1899509362dbc356822301fa2b5400bc99713320f644d089071226245452b82c9097a005c3d389a2802f266420d81e50dde0ef4439840706ae19342268235045a226a00ac2c912f21f044a085b9015e0b542418171132e13f413f891302b60054108821513320f644d0801705360adc25e844708361bbc1de8221080e123a00bc15b05aa1ce42e084af0fae214425a8357077a110c1518347097a09cc3bd81cf039a095200ac15b04fe1c1c00a8017022a2652383c707132916e62dc8996944f12644c949eb9b2a1d340a589eb146105a6513899681831ecc060416782d2059c0624b83907e257a532c34305160cc2527c75f0b82299420a458f829e299407942bb8576293a24cc2c503ed09563958254869f163c4cc423d847a12641a74b81868e0cca0ebc1ab03ae1a025bfc831166a264a5bec7ef06e524fe49f8998956b24f455a4b7b934a1ee44aa84de8a872cc404e84b885cb265c4ad85b70dca0b9413e850108be150c0898495075d152624d854888770b1421d4b778852053420d42d389861bdc1694a5988d629644cc4adf933214fc2ac462797862f1400c862715a114d64348b78830f12a424d8696830b110456f40d1830e061406840d58b8e106a01dc03b007e03521fec017001e) (ReplayFast.packedGroup 6 0x274c4d240af827212fa056c2c713bd028e31c86de813f04ec35340878eee1dd42f140858b6e256c2f6407b932e1b94581406b86b22722031c995011e234202ac73300a9018610984e680ab2cf416b404d857a1c4a025cbff0c1e22f201cc995165a1c940ab401d804627e200cc1b3035a06bc586401580aa264c00a89950072018400c87b9120e244c48a890f14ae0b2417486f70096013400a8995007201843dc86f71a06293414585d7196a0a7414d8019199200745ce82d901220c3459682bd141e2fe43998907122a243c6a18d1903b220fc15b8cbd13322fa45ff8c2b19a221945f9883d181212ec44082b515ee0d441e58087134636ac26e85950bd6133454f8acf0e16349415087510f4a27ec1e683a50eb236dc031829d05360adc4ca828b16fe1d7c6a1872900d637443c080c90c81018e6e889728097027c042829d05360d6403b80710cf6163c2cd8372803301345d78a4d199200745ce82d901220c3459682bd141e2fe439987b9132a243c6a18d191342364c6e88055015e01345268039003a2cb415e8a0f173a005448787b90592374402a84830032013400a8995007201544d0828b0e5229342eb8cb5053a0a6c6e88d93199200745ce82d901220c3459682bd141e2fe439987b9121e350c68c840f13260ad40478bf51a062a1c39e87d10e8e0f2c26e8cd519d62a7c692875102962d94615804b03b220fc65e8087153a17ac03189a28097005401c829b053a26540478b650f821efc03087f3122a243c025821d0d261bda025c01500720a6c14e8995011e2d9416482e90f821efc03087f305161d7c1ac8915121e2a341f6804b132a023c3dc8b7f00720d6400a8907122a243c3e087bf05920a1c4bc87f3132a2a344d183ed0936041c0af80210f0201dc03a89db1331012e13b8b750166028a00cc995053a0a6c5d78d4313262c6c15a808f05aa0ba41a28d03003205445b24019932a0d640478cc90516175c65a82d901220c345fc873317ea2a1c39e874709ba26b43928d9313422cb468c8c2b11020f2c66a8ceb153e34943a8814b134636ac24d848f0032126c4ca808f06b20c5c03a8b8301f600840d78b3680332ffc5488add197a334457b80ad0096086c00c8b3900f616b2057c75f05160a6c14e8bc3196a264c58d82b50bae2dfc3928bf51a062a1c2a7873d12d21d1c1a584dd079633546758a9f1a4a1d440a580af03b220fc15b806b13322fa45ff8c2b162e183c1ba848500c6268a057c015132a00e402a806105921ee4487899305d2244c52b808505921ee44878915002a00e402a87c10f7e265403087f313260ba437b809f0516023c3948b7f053a0a6c3af8359120e01dc038895d0cf6163c2c98b6512f20fb44cc815f16cd02160428a8b134502164ca808f06b2035c01080b30109027e4ca808f06b2127c03a80d7004202cc042c9a3020e2dd2035c7c10f7e00544ca803900c21fcc4878999163e292c0af897880c736ac0564061933a027c054844b0f6101564ca8359059217044c9404d932a005402a8039009a243c52b89131516268a02ac99516fe0054031801d132a1ee45bf805500720d6400a804d121e0b24143897900c2264c04789ad00d6264c02c899508ca05341ac816f005a1af40c081a480d7136c5b489a280c701ac4ca83370f72005401c801d12260b24031899280d7136c5b489a280c705344ca8359011e26b42e080f3004a00b41948071016e17d40d0807f0302044c3cb405580aa00e44ca8015009a24544878063050e25e45bf806100d605bc37b83ec80d726545bf84db16d2268a031c995066e0b24031899506522dd4059899280c70b244ca83590b82264a030c15f1346136c5b44055802a26542ae829b053a1c544c9404d933a027c55c81cd022900e60308c2b133a08d400e8b9d05b202441868b2d057a283c5fc87330f7226541ac8015120e244c48a890f1a86346452b82c9149a332403183ed013a22145c086b913262c6c335833313461d7c16a8725068a32d424d837b1a060f242eb84bb17ea1d1c54384dd11020f2c66a8ceb153e34943a8804d121e018448a823500c60b244ca835907da02745c08015007210a426d89a102be25e40ef834e8073374408987b9132a0d644878061122a08d403189931a060fb44d1849b059222143af809d066619ac58d8693043a293400e8b2d057a283c5ce80151a862da401c8baf0f7226541ac890f00c2245411a80631326340c1f6809d0cd6175c5268cc9196a30ac00e8b9d05b2024459682bd141e2fe458d872507922fd45438881079633546758a9f061a1ccc25d874709ba346469287511346126c1648885053a1d7c6d586b917021a4c00a89071a8607643e48cbd17fe26645f480870c1e19642f58a9d12ba1a0c56787a500ee077c15089fb0aa225e41d283cd02be36dc58b8769015e190201cc0390bae1c941ac809d170230ac0af8b17175e332465a82d901222fe41e48bf5150e22041e58cd519d62a7c186873309761d1c26e8d191a4a1d444d1849b13322fa41b8865915ba305c65e8cd115ee1e944fd83cd00aa012c0438a7d062e28542a980ef15c101566d589a312e603dc43180ac807325e414381df0f622dd41768071114202cc05c855101b205dc01c8b08809b1e5c0bd85d7046a2c6c5ce8b2d132a264c39283c91a06268c1bd849b196a))))) (q (q (q (ReplayFast.packedGroup 6 0x36a022c17b133d010e4ca8359032a0b144d1849b00020dec0e4829d1566267437b843b133204d40f780430bbe2434487817b133d010e000875b032a07244ca82c51346126c21d835903de06ac1bd829d1566267437b89990c7a04b409a8137132e10a402283e707d2011c146868d03ae21ac13d895d00ee0bec1e080d500f21ec4050804306be0b9447a897e808f265406c8047011e264a023c2c500021d6c0ca81c9132a268c24d843b06b207bc0d5835f008a26640238003012e0c444cf892f09f21fd43154047812a268c21d863d039226640ca82c5093600041bd829d1566267437b8865089a1d6c4ca835903de06ac02280471b2a0fac2eb8cc9196a30ac5ff80c9175e2fa410a860f117a220453781d9197a334457b8233173a265c106873509761d1c14b827d0d821fd468c862b1a4a142c3a887a507160c442f286c915da243453e8dd10bd6350c4b941c7800603d206cc71d133d011e3ad8883062101164cb8429000202543ad81950392265416289a3093610ec1ac81ef035618f44cc837b053a2acc4ce86f710ca032409a81d3038e113402284431452237459d847b01aa011c2cd83ad06be0af4341860d101a07442a6824301b21c7c1018781032e21f206cc997076210ac1584045934610ec31e81c913320654162849b00020dec14e8ab3133a1bdc432875b132a0d640f7842903a6071c22681ab019202bc13e80450f2617dc15e8077101a080c290824113250116002875b13460dec4ce86f70002224428a804510961c6c18840458a420ed402c87b10142011406c83ff13250ac6395878284071d6c425871b0621074e47b88f9125a1b5c1d841c783ae2664346866502260ed418888828357268c21d863d13320b1424d837b053a2acc4ce86f710ca0d6426182d30f3a1e6c2b7844d0b3625740e981ab10d601dc0e382fb0406265c21483930c7a080c4cb842912ba074c146899d0dee26641bd83eb0782025c06a83ad00f21ec4050804305ca23d44b2889d056228ca1c9c47b08861ffc00485f70bde0eb422782270b561994089886107690b965b8869280f3265c21480790835080e4ce86f71332177c47a889a83df266431e89a306f609cc39b872f15f60bec3d8807700be25741ea80db10fa000c58341cb8dc213820e4c2c5132a0d642e08992832b268c21d82c506f62e0c0e4819180022c144ca40c9934611041bd809516ee265c24d82c50eb604d40e5845b08ea26644cf89930c76005438e819104e605ec48681ef02b621c43d1842107260d240ca848f1422080c47186f7019220da0c8c9a3139a14740c883930f45072e4d182c50002072c4d1844106f62ddc4cb8001058a126c1de899d0b6e1bdc21d863d0eb626641a586e506e623d4480889d0a86113417288db11b22e02172c72b0e3e1c5c17243bd86f621bc14e8ab283df268c4cf8849133a07bc220837b16ee265c4ab844d11b62dfc4ca43a9932a0d6459441cb86f62e0c4af81cb14250e1e3d88a1283df268c1bd844116ee265c4cc857f0dca158c0f785b702d10dce1b9899686eb16dc56a43738dca21020f4c4950f45025604a82c50512264a04ac28b13460dec0008373132e264c468809503d10dce4c9899d11a21bdc04d809d060e2662082c3470661003e00787c902090d862d68aee862b06243bf4311802a267a183c99d0c861f12161c36f05850aae38f87aa82a7054c4dd8996854f265c2148984807b0a2c01e41d183a2152c33d4269885e107a120c515132a023c16d423b88b21702112c1bb16862e72075cbaf04d103a669d8d2501a72d3c12080a793ce3342036caf7007f2c4c28b4031934609c41b4831500da025c21f878f132a0d840188075052a0a9c01f82ab01a6089411d837280db01b44d184a7087e09c41b4878f0f160a541aa8995094603a44ca8355062203ac18380a705cd03a61b980e915ea264a1b9c3bd0839029e4ca80a70ae50dc62e18a4a86af1ec427a42c38f62092a017c99501c200ba019c99f06ae0b0c1638295134610641df844900650d5e011899680670f943e98a4305920b144cf89a5134224ac39482c301420a441b08a6b1276007401984170f6e29dc12b84c110d2140c13e41bb83762bfc50e89f10bc90d4e1b2833086a3266452f860e869f1ba4331434b8c6a26e219bcaff11da06ba18ac9a3087e0f6a187c8c911d1069e3de830f062a069a186c99f127a1aba15cc81716960ae203dc997119201ea054c0a90a822692179cd930e1a34f44fe82f280f713f403d42f393f60bca180c35913290bce4e882a1154d0b7e5ff8aec857b1bdc33d41e9885e07a215ac9410fbd0a8e19e8aca850712a424e80b884d71c8413c41af835e2bfc50e89f116a509a60268bb7143a2d0c132cb9d16a509560ef8aef0c322e7202ac72d00a909066768a9e847f33b4550423d99da1d22119cceb154108b64da873e845726d466b422387961cfa10dc3cb19ad08561a98bf684230d4c5fc420d86a60c32048c09117ed07ee0488bf883eb024418641e587921b720f0c3c90df9077e1e48bf4837729cc36d41b394e61c4a0d7c2bd0db5069624a84430839068616f89a483032b344cf417b826e21e20b7c86d0751055e1b1823c828f2ad44cf410b8a92268a055c1cf015503fe14189f281fb24e44e740ef8fd62682067c1471329032604e89ee8173) (q (ReplayFast.packedGroup 6 0x29c11f43158aaa2d8418a41bf999232f4668822314de13746c98d190bae06fa1aec99500ea0d6432a431995ce17aa18acb4b0de10c461ac8a0885ff1b9409d81430db108ee6648b7304750bce4ca808f07510b4e1c8839e857f268c1b6875685470b14164853684a732fc66889b2831301c459b415d8bae29c204fc6e10a3501ae60b809f182900ce09c813b0a61005e00b89a500d600cc0a6899707b2267a05cc8c90172268a070c99f0806098205cc30f08fa0fac1b4869c80d7005c0358033029a265c0ae8159134a264c4aa80b9132a00f6173808f06b200f4079832d057e267c140875f15861eba035c9a31326005c019815902ba0b9c28a89a5125a05340a989970dca06244ca83590d5a03cc044899f0c2e01c40708b848067264c28a806b0065093e4d187a306d20e5c34e423b8bae2d3a0fcc33f013223420e8c7af16f5061e217828b11a202643764033830e264c4ca803308c506364d28955158201e41c080b8830f061c00b89a5132e16143728993125a14544cf83d90e52232452a89a303a21104041818d134611044ca8359095223f4077836912b21e8c277851f072e0ffc14d829d03f20d220c6c0b907021ebc0c6841283f302244ee4083933e268c2208729134a0f642c286e5125a190c27987db0106063614d829d08360a0429d8277061a2d74093825706920e5c0224187802e2694496899f030e2dec425818c830f268c4c98017132a267c220808f11a2175c65a83591a321ca428a823b1a8633244d2892d0c8637f42fd85130a220dc44bc81870316364c2208d03163606cc0fa8bff0c1e1cd44c98039019207ec025873d0e8e13744cf87291ba22654047892d058e0b9c502812708360d2424a883b0a561d2c0a581f917d22fca0fccdab132a183c5ff8c09069a29bc5a78d251a7604344fd8af713a233444438cbd15a2176401741878b821ab415f875f108a185c3db853b0f5e22a40c381ed1106106c1398af1140906362ff85fb0a26024c454418b88820da45bb40c98aca06ea055c60f17fe2bbc6048b1317d22bb200bc993002e14540354017932a03244c980170892118c14a84610155005e00b89a28157299c2094017932603244ca818b049e267c6648993019226540c58cb5165a2c6c0d98039066e0dec4018b55197a33440fd804b168e29bc2eb8af7047e11045bb8d9316d20534542811f015630ac0eb81f50e660e8411182971a862ffc6e882a30c021d340a589930e52063449e8be90c1e26543928b2d1636340c6868d2704a61ca449e8015002e2dfc0fc42539bfe0bcc2f58a7d03c22e74372858516fe094c51642a38e5224f46c98423085a26540478d430a2a346459a8359002e2dfc6928d0305461d443d28d0d021e052c4fd8d21161a274469b82a1154e37fc00a81f8849f265c4cf88c90b0a1b9404787290c7a0b141ac8b7f10ce28f43c141f9849e1ebc29a40ab839a07e40ad822f01560d5a0d8c93d129a25bc20181b085831374069874d0296187a086cdab1a1a2904690810c831726541a18b3480cb01943de4189831606244ba42b1888209061bd8240819303244d141458dc21bcc34486ca823f125452940c9823e265c2c286e514aa23244cf8729127a0dec220899309360b1433e8b6f002a093c3d7852d01920e7413c863f0b3611ea08fc99f0e5211041f28b69092a0dec50c875f16ee24f44c9867d002a093c00b87af0a6a2dfc4ca4017828a005c08f42ab889a1b020c6c18d06290a3e029847c84d314ec130881516b9098629d87bb12f5093e4cf853b04c1090e350824f114d09060a6826884770a743ea410d93f627441cc888705422534086406b80d62652115cbb7066d086e34783b6840b190c4d242038c1e0d320f7c9a506f61a8a03cc29500f1076e57b823e81ef267c3dc80f683af125c1ae86ea81a732f406941d395de13fa0e8c18b03121782069c22b01a500fe576803e81d332f44fd822b01d107264d2849b06f611c20e3cae91ba2165a0d5c75b055506561508d1912a5064624b848d135d05ee4cb88c913ee256c3a0827c8213180468c8d2081ef0a3c4cf40838106269206cc9a308821732060c99305820314060802d01ed02865e18bc516720c642d6409580962fac41e407988922862023ccbd0435011659189a080872a944d14001932a0254021899f0e3a00544c9899908b62124064875b134600045bf8b1d03b613e423580ad008e023c5bf83590e3a00544cc849b058a1d6c1bd8001026a240448489050ff605ec31582730e5e287c41c807700f21b5459d86f7124a113413e8781000614440224079932e0acc46d84e10ade24c42264047808e1fbc03c840d0f62064203cc9991326116c0478849133e2dfc00a81db163a11ac05680470daa190c59d87ef09f20d6424d82c50dee2194226823b053a2dd45be81090b360af403b87fd05f609045304047811e265c46d844d06e62674355863b122e0812022c197012e25c430240439346126c162837b000210ec31e819503920a745598999132a0d640218901120e241447989551372265c022842913460dec1f483b90dae09cc57d85cb01b50116022804705fe2b4a023c13502f6267a022c2c51346126c000837b053a2acc4828907133a1bdc09a804512aa0d644cc89a309360b141bd82730e5e20e457d80770f62249402f827d038e) (ReplayFast.packedGroup 6 0x204041846d0ebe0f12041c997127a1b9431a85c88103050409f4051811e2342017c6350435008601789a306f626941b489a10702008426880ee804300844cb802f13460dfc1be8995014a08bc22083590132264c01287cb140a0b9c038830316c60d644cb815b0b820c442058345016a069c0db402f8192020401785850dca020c464805114aa0a3c4cf405180420144040802f119203242c286e50106267c23e87d3002e1d7c2df8052819300844d1896d10dd00be010815b1346110419f89a3132e0084017826f13261ed414e8802805f008465a8b9d05b2265c0418bff0c1e264c0dd81fb00960b640fa87350e7a2c6c0dd809b109e350c6d581a9132a2cb4165822f06b205243928025016e2bbc01787cb056e340c60483f91bfa2fa41a681e1162637440df40c7892a106a05bc29b16b5020e040802102b6268c04184a7049d020e06386351346267c4c98021166202040ad872901061b3c35d88d114b61e8c43780b707ea12541cb875f0b0a0f64222834914aa28b42cd87af0e362602041c021133e031c04087290c6a268c49e815b021a1b942c283d91192020c04080c7133e005c46485850dca008406487290c6a268c4c98b3102b6126c54288d1058a111446682ff147a16bc3d1835f072e2c62041c4f305161d7c52d844514aa020a086c0211346056c52d899681930a5415d40c7804202044d189a5093611044b682c504661a6205bc99708522ddc0c7800d075605f2058c4210872106a04cc4a10c9902060108993005501262d888ac805726840ad89a308822cc44ca822f06b202c43e582bf033e124c250818510de109421081890f6100864cf80210056268c25380c9125e01241c083691342161405c40498192008402485850056268c2538081125e1b9452a80530171012601589a11326268c253869d15ea0122040c0c9125e008401589a3094e02041c083691342161405c40818056268c03c89928043264c01589a3094e09bc040837f01320082053c9970346086440d4021932e05344ca835d046e01d41ac82e716c600842e082e9016a102c05b807e8103265c4c9802b134601e62538995046e01d40478b6309460534220869d083610b4072406586d2265c0a6812b0f92257c5be8065073501264ca8237016100f637086ca807332d466485d7066900ae4cf802b134611040648993185626545968725009a350c308808f06b2340c024858511922c6c01c833700f237f4040847d0702029c4c989950192184401580490b0a232461589a3165a1c946a18d031636013401c833700f237f4040847d07021ca449780450dca11043af829d088a00f4093847b116622fc09f40a7865a2d6c35a8412810334643078bff009a07d439a8cb50976008c66485d70e8e13740fd804b110229bc5a78d250e9e3744372844106d2062c4ac8b9b03be2d5c65e85a7014e34344fd8d21079a0e641508d37108226f203cc0c900f20124394802b121a02040774049932626546818c2b0c1e2ffc596804d03ea1cd43088cb5097600ac0118cc90bae1d1c26e808f06b21f2c6e88d4313462684266818b173606bc0fd804b110229bc5a780811bfa2cb402681af03f6183c5ff81f50e6a32d425d802305960122040c9a306d226544c9808f06b21f2c220849b058a055c1e28b3505aa0d140768043868a26544ac82bf00860ca203cc02b069501266ca8d191b5627ac1008aad06c100ae615860f17fe2e7416c81f50e6a264c4d18997009232d425d814d14b6364c6e88d431b5606a44ca8b2d004a0d640d7899f03f600ac6fe807906fe2814173807103ee0eec6df820105962bba03cc993132a340c615860f17fe2e7416c81f50e6a268c4cb8049196a12ec59681af03f6012c440822309ba267c0158dfd011e0d643e585d70e4a053452d8d93134237446a18dab1a3201e46648a6f169e34943a7814b1636077c5ab8201197a0fe42d38003021901260a68186805726541ac8993011e1f2c4cb89a3029a296c4d087290882120c24d82c50fee2a145bf84e50f0600ac3d0804901a20a4c09085af08f614fc040821d018d034613d826d07bd032606489a513460b14467898704de0e1a064c9a513260324020899481932694162899f185626944d18be90392212431a811f0dca37fc4c9802305fe18b406889a11b2636ac58d8cc9196a06cc048804b110229bc39488c90c1e2ffc3968735097614c43a38d19132a00e45bf80c909822fcc2808dd11a862d5c4b7820a81a3268c0e489a508f20dec4f6811f00462124372849b0c6a18b417f844d0882264c4ca823f16fe0904174808f06b20cf41e288670f9603b414d89d50f1a236c24a81e900061cac0ac83bf152a0ca403887e111de0c0c2a880d10642132419182af0559090611988c9083a1d7c4ea41d996361ea208fc997134a268c2208241134a268c4cb814d023e0b141fe898706ad047e4cf836d0bae30ac65a8b9d05b207d45ff860f0e6a12ec6648747165a06bc0fd804b110229bc14b8995134a268c4cb814d0716268408f8d93150a0dec6ff89931a321ca45bf84e50f061e840248aeb0e96350c33e814b03b2340c65e85a7014e34344fd8d2113a234dc1508dd1154d0e2e4d18997029a296a1b6c9a511aa264a1b1c7a10f3e0124549423f86c61baa053cd19014d08ce1d1838d08e1029e3d28d250466))) (q (q (ReplayFast.packedGroup 6 0x1e320dec1bd12c105e621483ab02f107d64a5898c83d310fc1b48a1883cf267c495861283cb0da429141e186aa25f2028c0511811077e37b886483af1514346895c830f061c6c941d18ebe0cb20dfcd210bae2b8a077c09101dd06de37d86f50ba906364a5818c815b07fc05686aa836324ac0e841a98baa0c5446e8606834f1ec44b041a384a634320cfc23b1a0501b60368d0c8323252c1fc418f82c2290a0c6caad0b59062e29987a708350576664815c83131d9c6d54187899a268a0c2c5ef123905d644a858a82e714442b64159836608920a6c9a512aa05320abc9a512aa29220a6c7b90a0905266818038828f035c4db413f932a2cb43928052824b32f44fd8cd115c62cfa019c0330375023656f88c909ca0462021c00f133a2654046822f089622640e78114808302e44db403391da2d22011cd2100662b8a010cd9d0249003e00789a1134611041b48023004100ae66485d70e8d008e4ac80428043003c4d089a306d200840158c2a8043340c00789a11346062c4cb899f004633245cd82d9165a06bc0fd804b01de0da43ee8cb50e7a175c3a384dd132a1c940108601099a11046d58dd11a86365444080390e9a052c3ac8b1b059609545ab8cbd0b4e343459f89fb14fe37242d0847f136e035c59a833d008104d61d28760825727443b0412593a236e208fcd271a79046e692874e821b349469e40f1841a1cd2077c1f50e6503b6106873281cb37f43b540e39bfa1c4206bcdfd0e1d03466ff876a819337fc38840b99bfe1c3a05ac3470665029e06889a2810b1b94042408182720202052c1350569027e40982b881330dec5c140938c6a027a041c50d133901ee0a68a5a80f309844cf4069823601ea032c34b1339014e0f280518376077a024c9570f19010e4ca807514460bca020c9951346075c1b5808f06b22cd43e583c509360d140768042805f13743a6400f801e2652012c7af0e8900760b4888f16d5003e4cf800f004224f400e838116f5007600e802f00f2268a007c00f06f6268a007c00f005e200c4d140178166035a007c2950536007441f875f0082267c0178729004a053449e808f0042268c220812b093a1fdc17084530b6603c41398433002e0124010875f133e0104017814d13461fdc00e86350dca161400784fd147a21ca024c049046e0d8c4e0879501be0d940344049809220ec2c48b79089a0e143ca82cf16d90126092806480832a0c017c99f005e26944cb85850dca295400e8053134600843dc8585127a0a0c05c402f932e23244cf87290b0a24f4017838106de14b2017c041132e16143728a55133e007401089a3001e16dc501899711921b942c2888f134611042298273127a0f3c3948021137e211c2f48625005e22cc155400f927a268c22083cf093a04ac46487290ebe20fc14e829b088a0b8402482cf0866003c45982d30b1101262c2893d1346127421b8053017101064d1837b011e267c4cb802306860a2c1a988c90b0a1b9400e89a3088216dc22985e3002e09cc3b787650f2900be44788470bd209f200ec9a3004201044cf801d052a00bc27a804880830084017899f009201044ca4049934a255433f40418042267c02088190a7e2dfc0a34041934601040108635133e24f4394814d0fee005c02486e700a21e6c370837b088211342c1808316ee18ca041c1e70df222e2028c21d029a268c1588a85011e21cc3c1802d0f66192c05f8a5301c605344d18a85004a11040eb837b011e108c21680e503222c644e5835f024e0b3a024c99f127a18d4024899f127a18d42e440498c5a267c4d180410e520ac40a68a850fee11345bf87828083023c020875f078901064cf80410042005c01789970566232439485850dca24f431a8445010201244ea846d089a100c13e882d14a220d448e86c104b61a3c3344049933e0bfc4cb402f934600bc14a8021133e008c4cb8a2f031900be4ca89a3088218d40108051005e26944aa892d133e29241c0884d009200843af894114321bfc45280a3132e1adc2c2888f04d1012600b884d10960e040108729125a255404784410c6a01240a6818b018e020c2c186330dee217a041c0210f7210cc426884b0e52258c4b2892d0c6a11345bc8873123a20b40168083004213ec37b82790bfa024a041c27d08061cc436080bd04b6216c10e868f0cd1012639489970dca1614464844514aa09e4134402f80a2267c394893d0106268c5b4842d084611041bd8b77029a2a143fb802503ae023c0108017009225944b1890f121a03bc4f0843310d21a7c29a86f702261134403882d08ce21cc48e8a07036a00b412d8795014e00bc139819107ee0f5a024c0510bae332465a808313460dec401829b0afa30ac3078bff036607d439a84bb0e8e267c5b4844116ee364c6e8814d150a1fdc6a180211bfe02640a68a850fee023c0ba817312361b9417f80490ab102665ce81bb03f6012c440809916ae2fa45f940998c02340c3948cb51b5632f42d382c116fe13940d84083811e268c04c836501061d7c50188668107265c37285850132267c49e805111921ca42228081004220cc41a8a510106100c3c6827d089a097c36088b71176133a04cc08f133e02643af83c48133008402880990866265c4648729002e1114041846c813300844cb88c9002e24f4372858514aa023c1f085bd111e) (ReplayFast.packedGroup 6 0x9bc1d0802b165a071428b822515c608042f58b1b17d2060a0e2cbaf17362d4c61682d9132e18645a48be904bd051e6d5801f175e2e6c4cb861903560b645a4826f185a22041d0802b1992183c0e28cb50bae29bc6a1899f1a0600e44ca872517d22cb41288b1b17fe07ec0d98147044a08020f5c99f026622bc42941c58ff20a220d5c2d9169208445f4883c830f0a2c213406d9b5630b44d2863b003e2ebc5cd82d9132e18645a4826f042233244d08d93125a01b43af828b196a175c46484bb0e8e17940d8888114de267c3948d43088a267c5f4895704be25bc114406d932e269404d88d102b612d201bc5d7196a332409c81410a56161c382834d029600e445189fb006e0a84313898d15da01b2012c7b3133e1ca4497884516f214ec01240ff91921b942db899f0e521ee449787c301362c840bd80ff005a205405e40258eba00944a0404180821d9c0c38240830b248c0e2407b8b0a01ea07fc99f0f7224bc3e1821d132e16140d581eb0c92140427e887701fe03dc3238217130211343b185f1030909464ca816301361fe432980b700ea0ba43558921016628020e2c70b0631056e3d9899f125e26842bd88c907b2211430b87b70a76250412840ff838a056a013c0ff004e0b9a0aec8a313f605720dfc1bf14bd05e6235817882bb05744d14297823a11ea035c06b129a297c114c5170163340c5a780b1133d0806681899f0e1a047c4fd875314160a82058c22515c602c401b8601113d0116295896f008903be6648a6f0a2e03ba0e2c84b040105766d58228806b2fa468c8cc91a06060c0d18d21023e057414b4027806a009a008c9a5038a0dec21b843f00220b34506405394be234c02942b98a16097a0dfcbff15b5043668c8d03037e043215bc0b9047e36ac4a142b5901a117200dc9a3129626f429586f1003614441768b410b361732060c46b018106660cc85a283cb36544d184cd1b5632d402381e5035d008e68180d30a2e340c4cf88a3021a008c29542b3933e22ac59989350809049e4cb85010c2a222c093899685632fa412f405182b22ebc4c88050810b140404242af963608c659680eb175e1ea4028422993423654266803680a301444608ada8443234c1c141af996a33242eb81ae826f265c214813714d1081e3138036835f145c058415b919206bc0ad420191921ebc0d7c87709fa16020adc20104f1049e28085e682330fac4b840ef8bae02c2071c44d0b5e21cc28888fa816334640ed811b006e27ec0868d0315c9024616c8b4917d221d203dc8c90e521c043d986170982140427e87af061e095c4534045914627ec01bc14b01c5007e39c89a3133e06bc394809b008626940ad8441003e1d7c277885114ee0e043a284b50eba25043d989790a762a2200fc99f035e003c02189a5003e0f644cb88cb1329007e007807b0086269431d899f035e007c394809b125e056c007858512ae00dc02288c90702111443788b3053a0d2409387b105ce0a0400587af046a13f41038917046101ee4cb88cb1329007e2208cb5035e2fa402189a50c76183c4cf892f1a06056c0078c2d06d229143d1807b09de33241cb8425132e2e6c14d829d1236175c2c283d905b208a404880ef17fe012c0dd88751102086c52f803914de145c1128ae31b56265c4ab815b09de0a740588d430136269400f82bf04420b9c59f800b13f608d41e682a1040e04644c6856b122e0d1c4a28d210ce219bc4088d18852f27ec14b42ad92961cea0d7c1af013623420d7c9a1035e0da44d141af835e268a084cb3f0212047a0d7c15b134202c46a18a450bae332404d8cb51b2a2fa402189a50c76183c4cf892f1a06003c61684cd00f61e8c4378b9b084a0a6c14e82d9045202440778bff0096220410d80391b56007c110802f0296038c4fd8b3f15c6145c5968a5f035e21d2110cd2d1a5e26f451b831b122e088208cc9970136056c3d68207043a15ac48b87e50231088611082068233265c46484810a020462121c9a10b0a07ac46485010485010609a80408483034412089b681c729fc09580e2855727ec57182aa828f175c57140e3847a038c0a342978e061d9c072829706810aae690898d079a0a82154c23d01ad0a86381876701ca26dc14bc0d7047a08fc0c38942851f27ec0c680d682bb2fa40ae8998850727ec0c6ca7f047905764c6818d02b903b613480ec84f70854076426f842203b2134c03304210986115821084bf074c1a8406d80da348201fc8a3021a34b4697894b1a4220ac285803f15c5096e5f480ee84672ffc43a4225844a28fc119415d9a32248c385860f02b9095659988270ca1068e66481a284a715d431b424f8806188404f40c990fa09f42c68686808308f40648040848302e44a1823e83eb1cec0fa8942836705bc0c18cbf063d00ce0d9803302b108ae075804d045508fe6e5850e81c7372407140c99b92032211ecdc90a1d03466e880d081cb374407242379ba216a208dc297023508ce11e811a845f137408d4225847a1d320d8caef150d05e6512899282bb0aa40ae413782f2265a096c1b11349029609b80a48127024c4ce4069825a01a210dc3a10055083602a802a84172f0c5e28b390aad080632383788243269431d89c481b32694497863b0299007e00f801b1346048406c41fb97fe183c53841cd839e073416141f78afe)) (q (ReplayFast.packedGroup 6 0x124c06e406d889a26545968725151e19d439e8bff0e8e01441a68115173a04dc006802d14c60e9c1d58873068e20bc416817d10ba07cc262801909be28e401589470a2e2ccc0a3405f933e269451c87b712f6209c2bb4045807e3464681899f134a005c4d189670bae32d46d5815104263324307809b003e2ebc4d08d930e522c6c6a1815904d203b44ca872506b202dc547873d0e8e01843af829d0cea2ffc0368231069a29bc01c811b008a22ac4468b9d028e017a040c0ef16262fa4576406d8136005c1098151132a268c4d289a1007e02dc1ac8061053a19d45ff89670bae332465a801f175e002c58d80ed04d20564547873d0e8e1c946a18d931a32267c4978d031b56183c09c852b0e0a01645ce8231069a00e401588a30a2e27ec103814680d70b744d840618136046419840598b0a1b94040403f934a267c497800b0c6a005c4d1896702a2026c109895516f603643dc838112ca258c3e1844d007e267c06c86d101461b3c4d287b9125e026c1b88729025a250428980cd00da13da01fc9a108522b24485891d112614542888365106603dc2018ad7068e25ec0bc887304ba1a3c40680cf12b9002e00b809b0016054414f830109b100de28a84eb1329002e00b89a312ce175c6648c2d196a007c5d7860f013601845ff80f109761d1c36a863d1b5605441098a8d015a2e744cf8d03006e0da45f4821500962204005813b12222d640488d1914be145c6a181e50056016409b400b9a06005c4d18967185a026c030801f175e00dc0568be9042a012c440899f134a2e743078bff1b56002c68c8d43165a00fa02cc02915d500fe2eb8039196a33245378baf01e212ec3a3811b01d62d4c43a803f14be27ec28b83cd054200ac5718d2d1a5e252c690882b0a162bb405d400b86d2005c0a8842912162b2404d86d50c7a01841098a8d12aa075c0054037815a2e7400b89a312ce175c6648c2d196a007c5d7860f013601845ff80f109761d1c6d589a11b2600dc48881ab110229bc6a1809100d500de00f80170136268c4b38c2d00c202b45ce89a11b26175c6648cb5175e183c5ff80f109761d1c02c81571a32350c681899f1346259c6d58baf17d2056413485e5006d055e6a18d191a06268c4b385d7199230b465a8baf01e212ec3a38dab17d205641348875107a0d3452f805e823326844cf801712ce054404d896105f21254012405f8a2e0464077403790ea20f401b4059803e005c0a8809b1346259c61680610daa18f4056899f13421ca46c989a50bae332465a8baf0c1e2ffc07884bb0e8e25540ab87b903ae0e04226815904d2012c4408a6f132a01641a3802501ee278c08f40598136350c0308bff0daa30b44d189670bae32d46d581510426332407f84b505d20a7417382f705ea016402f8be907aa21d4221840914be24744c285170a222b44058411f8d8e0e2208cc2ad005502b604d80170daa18f40a8801f04262a344cf80ad0afe1a2c44485cf0cd102b64cf89a5002e268c0a8809b132a0d64056875f0eba1d6c4b082f90cae10a40f589a0815b26944cf892f002e268c4b385d7199230b465a801f175e183c04d806117fe03c425d87470daa18f46d5815104262a340568ac906d213345f48957042a350c226804b110229bc00581151b2a06bc52f8875165a03aa056c9a5133e24bc68180171346259c2eb8cc9185a32d400f8baf0c1e026c0308bff01e212ec3a386d50c7a36ac10989a11b26232439483d91a861114134852b0096220401c8957005e113402280ad1a31045649782130136232439483d910e6201c2ee81790b31002e22687b9123a224c0058511056a0bdc17a811915ad03fe3af84b4815b267c39488c910e61114036c02d080602f2020c5170057175c382803911460aaa00bc9a301fe267c04d88d1134601b41628997003e00ac1ba85b706f624bc02080ad0ebe0454056806d058a00ac04d816103fe07f43d88995166a0d645ba8071002d04560b7878d068e236419940ff81522652056c06d15762652020c63512ad00ae03689a306f636ac00f8baf17360b644cb8619169209bc664860f013630b40d58881074200ac05682c50cfa26ac1688be917fe2dcc6a180a911a22cac4cf8d03196a00e45a985d70a2e2bb4571822514fa17ac386811f13f60f3402080bb830a28fc4c640418e060102056c06d13460dec04d863b058a267c00a8995078a02b43af8abf089502b61e28b35022a1d7c03881cf00161a9411a80bb041101b64cb801f00da0dd437285b7175e2e6c16c8619169209bc1088cc90c1e026c4d18d43015a234465a85d7133e340c547873d0e8e2cb40c3834d007205ec04d88d1196a332400f8baf17360b644cb861916920844547860f165a061c1a68a6f0bae09bc39e8747134a350c6d589a300da03fc4d08d95099a02c428b8b1b028d05ee68c822f03f634b4697852b105620940b7817b09d907ee6d5801f132e18645cd8baf114627ec1e682a1131a2c6c6908147161507165f481d282df265c0b7858a830f2ebc5cd8b5305b2265c30c8b4917d2074a0b7c6c7024d02b6036809b02c207f43fc899506220d6405b80f3015a01c40598976828f26543928b2d17d205ba036c997134601b40a3899506d2061c616801f175e2e6c30c81ab1102340c01c899f0e4a350c6648cb514de175c6d582d91692) (ReplayFast.packedGroup 6 0x291c25484e101ba0a6c01680290d8e23740a787ef096e10ac2bb88d701de12243c08b1706161cac261852504b226543f48b7515e2116c13683af07fe059a014c955017e268448088f3120a0a8c067842901ba0a6c10e899311a20364066899d0dee00044d1836b120e291c25488d906660d1c0778781162e1cac292865b1332035402180a712022c7c4ce86f713460dac05f88f3120a2554523846b0cba14ec31b8279132a05c4172879304e600a2053c0f70a2a144401b878510fa265403880a70ac21fbc08982a6805b0a8c21480dd053608744c988d1133a1bdc4d1836b10e600b446c8333068e1f8c3c1872b0cb6266406a8043163e057c071821d0852182c51488dd0fde0a0413c86370b26044c32f860d160205da071c41b0fde0a0413c82530c6e164c089865f05da038c0bb86290c8903e64ce86bf0d2603543f9819d132a2dfc5af40f78f261de430140ef933a1dc429780ef0fe610c44cc40ef933a1bdc1f68855157a19744cc40dd91b20cb206cc0cd133a1bdc4808a47053227942e886e30bba138443940cf9202264c4cb80c1133103364c98009133103060048064817f12644c940bd833a18ba007c009001e2672042c13d11920212058c9970a022c82010cd93199208ec45189fb0a2e2b8c690898d0042062406882b7136d02b659680ea8153042469089fb14fe1d9c06889b7017208f40fa823e81472444159409b8fe60fca01acbff0069016649e805880a3034c28b88a315c627ec690898d00a102465a0887a80a30f34381813501a2014203ec70300f901860a5806080db08dc03640819a06034c4cf80d901ca00fc14789b680fb08f44a182371b8a01b60e389b680c31d644fd80e514fe0aa44db405f932a023c1b34051847a02e44db403f8a2e0432014c9a30c761a5403e402789c6267a00fc2e703c22bc4148401786ca2992008c9a307d22be2006c1270b3900260048295134610fc0c7809b003e00444ca800d09de058c0f0400d813600241aa899f052a10fc0c780270cae24bc1bb89a1002e0034394885314ee0e043a285350a762502008c355052a268c21f818f0136269400882c50d860dec24d8507021614f42dd812f15620ce423880f902620e541a282e2801b002414a809b0019005e0048295087e063c04d88e1001b058c0f04009802e00fc00481cd013605444ca820f13460dec214841b086a10f41628359097a2b12005c99f002a24bc3e1844d11262474288851301ee038413c8a9706bd00264cf89a3007e0dec0058635002e054404d8213151a268449e800902760a4c345858d132a29ec1c788650d0a12a403b82c506b22dfc433855106060ffc006899f002a079c5a28029063900364b689c301821a42004c9a3132a02a404d80171346259c01f8009058a26541ac8867133e2dfc53d849b13421ca449e837b02a2084c00a8b350f6e18bc5bc815b089a11ac24a80c7001a298c06280dd158d002600489a30152265201ec99f0a7e20642ad4009802e00fc4cf89a1127a265453d89a30e520dec005863502a2007c04d8213151a255400a837103ae1134004803f133e00544d08995002e268c4b3872906f605441a38119004a03dc3af811e8013014401e875f12820184263854700f2028c29d836500121a04366852f0d12181c417809e807b00f448e4051933e24f4288851301c201163d7826a807b267c49e8995002e268c4b38729007e0dec00581510136084c54688e511ba1b1c4398199005a20bc41680bf017a0cac34780e70a5200f201fc00b002e268c4b385d7196a054400f809b042633243078baf007e24441ba8b9d05b22d24108826f008a10a41b4824b03720a744ca8b2d151e19d45a9873d17fe0e3c0e28747069a350c028809b002e084c4d18967008a0da4125803f0276007c0058151085206e414e899f132a19d41c783751a862ebc4888b9d05b22d241088a8f0c1e2cb45a981c5069a34642eb8cc9196a09bc39e87471a0636ac09b8b1b0052051c575804080a307945898be915d9011600f8baf007e24440058375173a0b645a4826f0422005c4d189670bae32d46d58cc90c1e26846c9894d163617940d8873d0e8e07141a68a6f028e145c6a180b0807f002c00b89a312ce0544109860f0136007c5d7899f1a0600fc68c804508522b241b4824b03720a7402f8051132a2cb4392867501d609845ff826f151e02045d78b2d01d609bc4ca87250b6e162c2958d43163608c40364081973a2d4c15789a312ce175c6648cb50e7a1d1c6a18d95099a34646818dab00da0d344a5850b0101014602f8017134601141b4824b053a05442148967037200fc68c899f1a06007c04d82130c1e2ebc09c88d30a56265433a8bff01e22cb40758261151e350c0368b1b00a101b62eb8cb519921cf41a68747007208bc0ae405f9346005c0a8804508520da420d843d04960a744b3890b037200fc68c89a5133e24bc681800b0c6a175c65a8dab003e026c1098cc90c1e2ebc3948b1b1a86056413480ed00da007c5d7800b002e268c4b389a5163603b413481591a860544022842906d2106c21a843d04960a740dc803f1a32267c4978d030bae32d46d5809b042633243078139051a234c29f80590a562e744ca8359151e19d439e8bff001a1d1c1d5817d04620d340158517028e2f1459c85ad0c4618a402f82c9158a)))) (q (q (ReplayFast.packedGroup 6 0x1944ce86f7060e02744688cb509760dd42db88ff11e223f40118cc90e8e258c30c8d43042a00a468c8dab129e267c681846f003626545968725045620f4440802b0a2e097c58d89908047264c4cc88d1001e268c52384a904e20d5421f8295133e195c4ab846f06d207a445a85a5001a166c3c387890955007e4ce80430b8a170c2e389931332003c37b89a3148e267c4978979003e258c41786e70d361f6c330849501aa110c011819d0c920f4433381c3022619cc0b9817c8047264c4cc800f175e291c4d18955133a010c4cf85c30b8a25e400f86e70052258c4c7892f0cc21f6c417869b092a035421f8b2d17d20854056883d1856083466480fd134213344408d9504ea340c6a1860f1a3236ac4a787f3128208e458d856700a615a411d84ad045e14640a584c30eb21db4040401f932a267402185c30b8a267c4bc8999125e340c2e38b9d132e350c5f48993001e2ebc10a8c2b0052255468c8dab1346291c2548725012626846c981bb0bca20f402a8881006a1f6c4c18a1b0d6607e42e4862d196a088c00f8cc90072026c117814b0eb203944db80d7047a29fc4fd88a30046252c15c403593261c94049899d0086171c4d1803511c2018201acbe91856264c4cc800f175e2e744ce80430b861c9404989a10376011c4ce80431326267c392809313421ca46c98359011e170c2e28979133224bc6a189a3087e018429780a517d2264c4cc800f175e08545ce899d0b862c6c0dd883d1856268c21f820d088622042f285c5133e25e44978d030b8e1bdc01489551a3236ac4a78947148e25ec297882d1666097c11d822f0296022c35986b10e1212c459686790069022e4cc892f1326003c4a78a470c5a199c47387550ce61a3c08988c302fa05cc31481c304ae1b12023c0d50bca267c39485c512f224bc2e389a3129e251c297882d1666097c4708d931a86255468c8c2b17d2264c4cc800f175e08545ce81bb107a22044cb842f196a340c06980550446175c023811b029600a46d58cc9007e27ec53f876701ca26dc06b809b0479007e04782710116007a052c4090cad01865f489931332003c5d78215173a267402185c3134206ec41e8c2b041a332444085e51b2617144cf89791a06350c01489551a3236ac29f853b0fe625043d787190f22194465a809b0072097c01f822f00c1024e58d8b9d132626643078be91856024c09f8a5e8127010c5f489990bae183c01489551a32253c4a38b2d1a06268c4ce8369132e10a406a843f1326003c5d78215173a06ec615883d041a220411d822f099a170c2e2899f12f224bc6a18dab01262d8459981830aa6068c690810913f60f343ac80e5136e035c11e87030f2202ea049c9a3099a340c4cf8dab114627ec1e6875901ca26dc06b823d14fe1c0c6ca898d1a422b8c0498b33105a1edc2c886508127060c0d981a300622ffa021c0431329014e5ce8052808726646158a4717d2264c00780a51102267437b83ad173a0b646a18baf04f6175c307802912aa34646d5894f128e267c6818043052a0a2c6648cb509761d1c01c822f012627ec1e682a1132626642eb8cc917d2003c5d7827b185632d425d874712aa340c4cf899d0dee291c1d68d43042a183c0148d191b56253c4a38b1b0376179441e8881014e264c09f8a5e814f145c0158ae316c20c546908b3305da02ec33b82de814b2ebc10a8b4d1079026e4c989990bae33245f4800f175e09ec6158cb509761d1c681899f05b2085401489551a3236ac4d18dbf1b8213341fd89a10c4e25345a489bd0bca20f40e9825f04060102049cbaf114604245b0831515c62ccc1768517169219dc1198a5e808726644c9899f06b2023c4cb8043133a1bdc52383ad096a0cb432b82f913260d0c4cc899f125e268c523863112c2125421489a10e5200943c181cb0b91010e4c989a30ebe1d743ad804311fe23f44ca808f06b212d4196899f0f6618c44b084290f2e26843f88a888087264c3ae875f0052291c58784b5133e010c1c089031546268421481c10c6217041ac8994808724bc3af8029148e132c17c89948053264c48288f3120200a43af82a306021702014c0291326023c4ca4029819a267448088f3120a241c4aa89931346253c52384a90052266406089970dee0dc4151837b11a2267c04d85c713d2053c1d680930086029c20e87b115e2265204dc029133e1ca44aa89051202264c4cc88d113460dec47982a3019a26741b886f7120e253c52384a9018e264c4aa890711e603344ce80291332241448082a30136030405f88d1133e1ca44d1837b132e253c25487f3014a000413980cf0a7e03643d98617068a03f40f68535083610544618435087a0c94189830481b30ba44ca40cf80522414483899311e62404151862f05d22652063c3ad0126010c05380c70f0623645c040a78e52234421a843d11b20c141998b810c2e0d143c188c30625026e4cf853b132a18bc1744093933a1bdc4808a4701260eb4270404384e6220c4cf8729133a23ac1af8a890f0214ec42a809a805b0b543d388d9060a0ccc18d86168053267c066899d0dee26840678429017e00044d1836b120223cc4838993148e234406c80f900521b9c4cc4029819a267401486e1133100a606789551326234406c80cd134210a405f8001120223cc48282a313460dac483894f128e) (q (ReplayFast.packedGroup 6 0x6000800f133100064d18011000e264c4cc88d50bae332465a809b185600045ff8baf17d2085430788bd110229bc056887514be145c0ed89a104f612ec1118d43099a3654596899f1a060894571814b021227ec58d812b044229f42f5870d017636ac0038d951342133403e401193260a2c1238994800f001c1458993048e2652003c011132e026c4ce8993133e120c00389a300520a6c14e875f002a0004327801f0936004c37b88651331004e0168995166a1b4c0098402805b0b140088997013626744c9899f0906001c4d188e511ba110c014829b053a1d7c394892b002a000437b864f003e00b402283470c5e0c9440387b70302125402188c7089a09f406a8781048a009c2c88883060626c403b85d312ba164c10f8855097101164c98b35132900b60088997013626744c9899f0906001c4d1849b00520a6c14e875f002a004c59a899480271e7c4d184430e5224ac37b8347100e247c3c0804301aa13ec0cb828105da1ebc2cd859307aa09e413987de800f00a43af8011132e026c4ce8993133e120c46a87291256005400086f70c9e007c4ca808f058a2cd41ac8b7f068a1b4c31787b70026267c00a87b7058a24ac4ce86f70c9e007c289851100ae001c16286f7052624cc4d18077093600da003c44d04fa1e044d18245004e1644184888309860c0c2848077095a0af428c85930bee259442a80068027011402a844d00261e4c5318781092a09cc122827d0006065c303860502a603544d1849b005a25c410c807f01e9015e3fe89330805015654c80458b1a019a014c993058a0c042e04011933e004404d899c80231bdc04d8011060e2662009c2c5011e2cd41ac8867100d004604e892b002a04cc00880ff017a2502008c99311921ca41ba892b002a201c59a8994801b04cc1a18347151202040ce89408017032c5d78c2b0bca097a000c0011345001e4ce864f0dee0fb2000c00113260a545794001932a00040458999132603044cb85df121a2674321899f125e1b9412185b706e600541628013013a0b54468837b09462cd41ac8b7f068a01ec0e8893700c200343c6872b092a000c22f8113012e0eca000c99f002a022c4ce8013013a02fc4cc80c1058a12744ca835900ea0f145bf81d1107e00042218007002602744c98995078a000421a82c501322cd41a2807506b2128c16a80a711bd001e4d0885300ae14ec02287f3143e220a000c0bf13262664162808b133a004c04e8995078a02641ac81d1166a0d144cf8b7f00ea128c497801505aa23440608643093a0dec00085c501aa12542148055134200a43d74001875a000405380571342004400388df02fe2b6423d826d0b360ffc54d86028003022c4ce8013013a264c4cc8995078a20fc14e82c506b207444cf8b7f016e2cd4497801511a20304321849d075a00044728a29000e268442986d308d601ac0398a170086243402a400181162674009809d017e264c4cc8995078a20fc162835903a2267c5bf80b700ea24bc00a88d10182190c24e837b008a2684214800108362e743f786e5144224dc03781f700b5000616c808b0026027405f8993133226541e2883f053a0b141ac81d1166a0d1405b84a3133e24bc00a8d030bae33246158baf17d209ec4688cb509761d1c6d582d5018208546a1849d06f613340008429097a004420d820b0fde2d24037883d08d602cc440862f14de00e46ca85e504be145c1128ae3029604243ac89fb14fe08f40368dc51286002c49481e28017267c4de800b0329015e4c98999132a0d6459a8345094601d400980a7058a02741e28099107e267c5bf80b7002a0b541bd88530da611ac3fa8073062e1fbc07d818a800f28a4472808b133a004c04e8993133226541e2883f058a0d640e8899f16fe02dc59a84a3125e0054321849d06f610a430587ef00de11ac3f48a590c5e01ac39580070dc205fc54a404586b2267c4c988530f6e11ac29d819b16ea14542898287020e011416d4013932a26644c9899f125e005404783c5107e0a7459a8345068e0b140da80b700ea0d64251808b133a190c06087c5132e12741bd80a700262dd413b846b00ae02cc1408a590fd202244228b5f0e561c744d084d30fe610a40bf82a507e612e41d6841b07a60ecc4b286e102ca0cac22b8551116101ae2288b51062e09cc414882100d5004e4c98999133e0054162808f078a026441f829d06b2074459a8345068e06d405b80750946022c4ce864301821f144cb837b002604a40a78b7d0316268407d86d30f6e0c5c43f87f50ff61ff440a88eb0f3e0322060c08b133a1bda05fc00f1331024604889a2814f045c0878b10812f28ac04b40a58bae332465a8d1914de046c0a44035806a02944118b32814b00d412a409b933200244c9409384ae093431940918b6e09f44ad851101220bb2045c99300122662040c78d027a275413e8495034a05d2032c4430825003e007899280ab0d1c02a899e803f264c00f80091331018655488da80ab268439485348083332402040538bd60802020ccb50e8e0102023c2c70c62281420d4043940a1fbc3634035903a207c328402b934626842668d951b5632d4111870502961d6407289b701ae08f453f89fb114600e40698031037d00a60ce8a888047268c1b485cd09e225aa00fc9931332175c5f4800f175e09ec6158955003e) (ReplayFast.packedGroup 6 0x9bc10884bb010a267c004899d06b2268c58a827d15a6007c43e82051012257403a82fd04e614fc4bd8827013e18c428280131472264c04784290c16016c52e81c3094a01e204fc27d10fa2b4c404895d094e29b2042c9a100b22e742f281b117d2220403ec25f008101e63c9851503a9019668180431a32267c023852b0bae00246158cb5001e2ebc07684bb04d205646a18dab0c1e2ffc04a88810082297c5f4887480b7264c047807901e602d403880cf0605011e03e8009185632d40078baf115600cc13784bb0422010c4ce89931a3236ac6a187251a06175c0428b1b173a17940d88881008e00244ce8085133e1ca44d18d431b56010c1ac8993011e009402d84290f3e14440018b151a5a34bc51d8aaf0636019403c8333100e21740594047808e010203ecd951346350c6d58043133e00244ce83591326023c012805b06d210a42eb8cc9185632d40078baf006609bc25d87470f3e144400180b71a32340c03e800f175e08445f4883c80fb220401c80a5029603044fd88a31a5a34bc5568a3b155e0c6c29083d304c61cac133848b00fa053c032860b0b6e015c2228a21118a06da03ec993011e01e41998345090d01e631882c7034d019608883690852264c047814f023a182c20d817d0f2610d421e81ad04e62b1417580da80bb003c5d7800918562cb44a4405b801e2ebc45580330422264c004899d0e4a30ac4d08d93010a2c6c5ce85e5036222040238d030072003c00485d7199230ac65a8baf006609bc25d8747000634640208191017d011e4558b2d129100963af80ff03a218c44b084950049010e6d589a3133e2c546a189930e4a18043e1808f00ba1134021805d133e2c543e1844d132600244ce808f0c0236ac4d1820504fe1d74289807d123a110c02385d7199200246158cb5001e2ebc13784bb0e8e08444ce8b1b0a261d7413f8993133e2c541028d430e4a340c45584fb10e62cb43d481b1110200e40178065092a264c0478009133a1b9404286150bb6268429388430c16039c14d814f02d605b4062827700b6264a032cb9d1292145c57182010bd62fa40c1404784fa100c202846d000a1c8c398897b068e0d7c360846b01860ffc1fd880b14920e0404f4043808e0a04070807900fa144459680a3133e2c543e1804302aa0a7403283810151010e46e88e5088600244cf8817089a26745028a190ebe0a6c02187ef10e6106c0cb8193123e15dc0a240a3923a1d7c0518009185632d40078baf04de12ec455899f0a76340c4ce85d7010a211458d8b9d06620cbc19d894905e2220402040a3934210a44b08b5b0fdd011e00480471326267c4ce808f040a007c524838113b22684214835901a1027e14b82e680f71d4c060404780ba011c405809e808f003c03d8a2900ba267c58a87c30c0200244ce8cb5040a350c6818c2b0bae2ebc6648a4913b2365406480090886003c4728993011e32d44d18d031856175c5d78cc910662cb40758261008e00e44408be91079011e0048c2b001e2ebc59680eb04de12ec3a38365133a08144cf8a4913b22684214838114320a746ca8b150a0a004c3008d431a06264c017814b018227ec02380b501462c6c3d480dc819311b4455803304de084425d87470192003c5d7899316361ea2064c1b1110200e4017814b018203744fd409f933e2c543e1844d101e130a03dc05d133e2c543e1844d132600244ce808f0c0232d41028d431a0630ac2eb800f175e332448e8893165a1444075826108061014137897b068e2c6c25d846b0f521d1c06180df0a1606c44408039005e202c52489d91b2a052c06080dd13f501764cf8009133a081458a814d1a06002461580d9110200e44ce8cb50022004c06b875f1a06175c66480091856003c5d78911006609bc25d8747133e1804017899d028604ec58a87c31a86007c37b887d06ea16340648b2d173a2d4c06e89fb0ea6030409685c50a260bb42f981f10c36027c02e882d00f5037659f8ae30562145a06cc00f175e24440198211001226740d88375165a099206bc0d70012267c4ce89a313261bdc054858d0702286406c8009133a171455540d993b22684214896106b218c42e040d79326267c04789a3050214ec05b84b50fde21140de40c9828604ec004899d040a007c37b8547019103460e886310381009621489a1004a2692019c00f175e00ca067c02715a609f2066c14b13f603066ca89a1134636ac26680c081972e6c2f240c780ea0d642a840bf999232d4052803f029602fa060c759018102fe3ac80be8183063400040bf8506000201bc0371325029e0818101014d017e02f8992810b04e4042407d801e0562000c00100fa039205eca7509aa269205cc46f134902ce00f8120815b00242ef89a48153007c1e1409980120eb44d2409780121f12031c0631325000600089b681170d9419840098012264a044cbe91332003c5d7827a81032fa44cc800f175e0852000c0d7000202e2006c00d1349007e00f89a480ff0004054402180020082028c00100a101f600080d080f7079c4d24077800207ba039c001039101be1b889a480db00041fe406b80020682033c3d91349018600084d680bb089c4d240578532269202aca891349011644189a4805b000402e40298f82269200bc2f9134900563df89a48027258c4d2401192ca2692003c539002d))) (q (q (ReplayFast.packedGroup 6 0x2cb458d8949047600543008469005e1dcc00cc14b196a049406040159a060024615800f0002265c5cd82d9168618645d78211019606c4440823b19922dcc6a18d95132609bc10d85d71a32184408d8cb5029600fc4fd80c0802300244ce80110df602b2009c99f162a25ec0048c2b001e2ebc4cb8b9b05b22d0c13786190422267406581b111020b5c37285b706e6340c2eb80b10b0a015458d852b0806350c043805d1a3201046d54005933e2c54004899d040a265c37285b7134202e4034872900ce23242c289d90a760c34336809303ba0072001c993011e350c0078baf0002265c5cd82d9168608441378009133a1b9430c83731a06267c61585d719922dfc1e286110ebe32d425d87470006005404a8881134636ac2f28039015602344d08d95099a02fa001c5d719920024615800f175e00044cb8b9b05b22d0c13789930c2232d425d8747011e0f1414e875f016e0b144cf8b7f166a350c108899d06e6340c30089a306f60184039806b16aa212404a8517004222045718d95033e2cfc01780cc8003264c0028611011e0f143af80131a5a267c697882b000211345bf852b123e26f42eb8cc9001230ac65a8aad104a183c0078baf0c0200545ff80f109761d1c4ce86f712960d641628d431346126c03080810096220405280031346126c1bd8d2d13262cd41a28359058a00244ce800f00e20bbc2c780f30122266c016843d003205f2001c2fb04e602bc221800316aa2cb4115400393460dec4cf891f0012267406a8d030072126c6d580031a3232d42eb8cc90a2e00fc57189fb0ea60304394807f0f02364c0cb80228003175c66480091856264c0028611196a267c0098d2d1a5e183c0078baf0c0200545ff80f109761d1c4ce8d191056252c2858d431a060dd45ce8be901020b640258b49110221d401c80a514be145c01f8ae313f634843a98dab0bca2bb405d87030ece0304000894d0479004e0098993000a184465a808f078a0a743af80b7058a267c5bf8b351a86340c0048c2b133a175c0078baf1992268c1bd807300c201ac040808910920e3c0258881043600e401780211b2a052c06089fb167e2b8c28b8b55165a08aa010c99f001226744c98729007a11343c187811186231c01088e5004e101430b8197032605141954027900a20042614021807a0e2444988010809004e4c980050c2232d404783c5053a02dc1628d431a06002461585d7001e2ebc6648d19002a2ffc30780f109761d1c3828b2d01d6098404a88810072228c4fd8753134636ac030804f002500564c9808f078a0a74036883f00ee268a009cd030bae332402884cd004100166a189931a06267c0048c2b133a175c0078baf040a00144fa82c9002a00a442c8d1905d21fcc65a835913ae1ecc0e8801311ca28a46d58027006e009c00984431346267c00289f50592264c42c82e906b217044eb81d10f660d1465a8b15001226741028d431856128c253807514da031c5f480810112028425d8033107a220459680a7006a34bc00c852b137a2c343e687cf0f3e247c09183ef14c6236c1a7841108f500de5ff860f0dee03c404c84bb006e056413480951102010452f8be910e900de004899d001e1bdc697852b062a06a43e6879f028a064c3c04035933e27d42eb8cc90e8e02946818039006636ac68c80091856003c5d780411146097c4fd8b530ea62e7403380c0804f340c4cf8993000a21640048c2b001e2ebc4888033042227d41648359134600945f4883d110200e458d820d196a09bc25d8075094604ec6d582e913ae0d1419e8d191a86175c05387a90abe097c05f80411b262c3400c8aeb00761322009c993133e00144fa82c905d2275c014800f0012267400a87f31346004c1498025094e01d402f80370c39004e4cf800513ea0b2400a802913262164174835913ae07443d98cb5001e00244ce87f31a86340c61585d7175e332401389a3133e00144fa82c913262164174835913ae07443d98345196a00244ce8b15040a350c61584a3094e269c53680c704e62fa40408089014202bc25d8033107a2204009825f001e2ebc0248b9d0bc9009e5ff860f0dee03c425d874702b209a4013800f17fe05645f48874804f02541a68a5f0072029401f89fb0ea6004c288879f0c0e03040cb87290f01004e68185d7133e14ac4fa8d19008236aa002c9930c22010c00285d7199200246158cb5001e2ebc488803304de12ec3a382111a3236ac4cf8b15133a08146a18d03003e1bdc51c83750b1a14145ce801317d2009c41e8315110217941768039014a097c359803f0b9227ec03d4027801230ac65a800f175e2444019826f0976084468185d717d220f444085e500f90096004899d040a007c0ef40059326023c4cf804306b2268c58a8035004e010c3188009133a267c58a801f09be0e044c989a3196a36ac68c80470a560d6404780251a0630ac2eb800f175e332400281410f320564076826909761d1c3828065094e0214214860b00b6258452e832700f209cc1248a35164e25ea042c99f0a56350c6818009185626846c9896f02961d64000823d14fe27ec451803911022fa441e4027816a009c181807500c900d6004899d133e2c54102801f0a0a004c51c89931a86268c65a8dab00863464023852b06b2023c0128d031856175c0078baf04fa14fc4bd80350066) (ReplayFast.packedGroup 5 0xc4cb8021003e005c00d8381143210fc4d140038006003c4cc4003800630ac0ac80070c322ebc5ff801915b5001e52f860f1331000e4c9899d0042000c4d0801f133e265404780070016005c4d1801d00360e0450c843f00022662005c29500022662003c003000a2662001c9931a06267c596804d04b626744ca808f1a860084615801f1332003c00086e50016000c0118baf02b2009c14a835b01061bdc2db8211012a005c1988a7911021f1c65a822d01a6001c4d1843f03d2169400880151a32004c02c800c8017002c012400d80160032002c00b0009007e005801e8053002c26f40278016015a011c00b1629005e00580168043002c23b401d801627fa00dc00b0d2d00660ec8992802b0dd4295801b11ca162a009c9a313423654142814b196a03a406040118c6a1bdc4cb8097013a0e3c05e81050c6a049c0eb88568017264c4cc88d50001001e1178a3f005d000e0048c2b0976018c65a4001932a267c0048c2b001e2ebc4c987250002265c5cd86190006001c4fa806716362cb44a48014800f267c0008997002614fc004899d0dca16dc003857902d2256c39180030022015c58a83731326023c005824f00321d7c1ac8a6a8033264c0478009133a00041b9899f132e1b942db80070af2117c009853f02d2256c0018287089a2c5420287311062130c503808b053a0b9a005c009133a00041b9899f132e1b942db80070af2117c2958003003201ba003c00f00122674000899f16362ebc4cb8b9b05b22d0c1378c2b0c32084406581b11102086c4c987251a06175c664800700d236546a18b2d129208ec00a8601005e052c06089fb167e2b8c3088950800f267c009853b128200244ce800106e614fc4cb80030dca16dc13c801d001e00240008013132e18645cd858517d2002c0038014803b05a422f895b0a561cbc022801917d2001a00ccd43001230ac0078baf0002265c5cd82d9168609bc30c82110006032c0d8888105ae340c4c98d190c2200ac30740079a060024615800f0002265c5cd82d9168618645d78211133a000c06581b11102002c11d899f1b560dcc29f844d163609bc10d89930e4a180439b802f0986001c5968d430306068c0294013933e000c58a897b0002264c3928013003a264c39280010006004c6ca899f0012267458a897b132e00440078baf17360b645a1826f1856186410880cb0362220410d80570dca16dc1b98d030bae33246a18b1b00ba08ec00a860108d200bc3ba8018803b14bc6ca8003133e00244ce8001132e00440078baf17360b645a1826f1856186410880cb0362220410d80570dca16dc1b989930e4a340c2eb8cc91a86)) (q (ReplayFast.packedGroup 1 0xc4d0899f000a001c00f40038062000c00489988007000c4cc4007803a0a54248802913460e0421f8a188007267c4ca8993000226740478023052a) (ReplayFast.packedGroup 0 0x2664000809b133a264c4ca808f1332))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400400a000008080005000000004000800089000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400400a000008080005000000004000800089000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400400a000008080005000000004000800089000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 91, 107, 122, 156, 158, 175, 183, 205, 207, 218, 230, 234] 0x4400400a000008080005000000004000800089000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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

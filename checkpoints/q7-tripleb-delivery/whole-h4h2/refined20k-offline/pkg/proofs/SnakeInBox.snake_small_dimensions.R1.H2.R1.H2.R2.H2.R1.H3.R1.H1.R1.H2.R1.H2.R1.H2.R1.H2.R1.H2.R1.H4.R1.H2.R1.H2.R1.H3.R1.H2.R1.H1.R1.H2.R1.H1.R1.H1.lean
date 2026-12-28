import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x12681c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1962ac45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1be27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c69857)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822e45a8a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0x14624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2944682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11b806)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124818)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x10716f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba35469895)) (.fork (leaf 0x13623c45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5602c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11d80a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c69857)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1101df)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2b44680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x104169) (leaf 0x11f88e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb5563234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a625c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11e88c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2744d88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd159b244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x120890)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x15224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235469855)) (.fork (leaf 0x13623445883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x4e01c)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe15c0f817)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x117197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc4d82302)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13a2444688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x79072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2cc51833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122894)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c69857)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb8569236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da374668cb)) (.fork (leaf 0x10a16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1111a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0x15626c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5a034)) (.fork (leaf 0x15e2ac5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1da3ac668cb)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10f18d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x14622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb6565234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a626c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23344684d)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x19a2b44688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17a2744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb255d2b8)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10716d) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xca58d240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1d3)) (.fork (leaf 0x15226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x87)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b448831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x110197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11620c05803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc4581300)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16629451883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x123896)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437869) (leaf 0x12689c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x112a23)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1da3ac728e3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x122814)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822e45a899) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xc7d8830e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234466891)) (.fork (leaf 0x18624c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1da2b45282d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb7d68236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x124898)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x10f1a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469855)) (.fork (leaf 0x15623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5702e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11d88a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12222408809)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x12622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2b45582d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x17a2744681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5d64234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b235c6a859)) (.fork (leaf 0x16626c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2d452895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3446688d)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xc2d7e23c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea19422825) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1a228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10216d) (leaf 0xd1d9c244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x19224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d633c658c3)) (.fork (leaf 0x10116f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758cf)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15623445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c69897)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13e25c0f817)) (.fork (leaf 0x10e1b1) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2744680d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11f80e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141fb)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4d62234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13625c49883) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x1722d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb0d5a2b2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd0d9a244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x120810)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae354698c3)) (.fork (leaf 0x13224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb8d6a236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee35c3b857)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [43, 59, 107, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x10c16f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1131a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19626c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x6a054)) (.fork (leaf 0x17e2bc5588f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f19b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc758723e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2b45288d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021f43a85d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1121ab) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04262))) (.fork (.fork (leaf 0x102159) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xcad8e240)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1181d3)) (.fork (leaf 0x19226444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2a452825) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12581a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c408881f487671a74597869e87630b8c54843af90b6217455043ad8ae22c842b742e785ce2a421cfca91122a0b920b5c16b03e90e664268b4b10950e4e48a82ea86a70d4c54743898ffa27921c0c7fb06fb1f04414407380e61424547437987de0fc434e43779516187434e437383fa17cc32285ec86df07f40d8861f0bd90dae16182bf03e506760ce8a9f032e05f434f419d8302067434f43638ee61de45504361909e2d1c429435f90be21640fa413b835a04ec0e1435d9016283c4254359866a10aa1abc57515090d46472835086ab2a4417f82e486a70584456835191d207d21a7c57915090cf651f84268677113420f433190ee21e40f74161951e22a40b088ac865f01bc054432d9522092c142432b9e763d2a138c2711af50ca61388d78864f09c46bb432584e235d2191c2711ae5085610a8c8886430854643431f842a321218dc21519050c6610a8c80847b08f463d4317847a31e2188c23d18ed0c2e11e8c74861308f4639423f847e3172168c23f18b50b3611f8c58859308fc62b42c7847e3152160c00b189909861308bfa857709845fc42b184c22fda155c26117e908ee11d8bda848309045e5428f84822f22121c243177908ce1218bba84532eb41148233173d0a2e1148b9a846b2a0411a410394fa040a144c7e113090a1617b82e48507185c35242818b92172c550404b809607aa13acd8f0fc63642138cd6f000235c2135cc5f0c063182134c7210e461c9439381f510e621d4550426786060ba20b6c16d151509965e98bd5048b141c546423f98a207f4629423d98de188c638423998be2b44630422f99163234096c12d02722a243208a8a842b31f41028c7e841f30f461d8c111596304a005c00b186e309a005c26504ce09845fe825d17de09145ef824117a208fc10a822f047208f4107800b1e923d1c5b0400b80162dba107c20f16f908f611e8b86847308e45ca422f845e2e9210ac215176908fe11f8bc284cf2ffc607426584c2097411d8c23184a30446098bff18162fec5f68bdb17a62b045ea422984522e240fb8b8a845308a45c6426197e2080c5f9425d847609145ee423b84ba098411d823304522ebc5d88ba9173a2e7c5cc8b8d01462e2a130c243177d09761208bcc848b0914121823f178109161208bce84872edc0018bb884832f140fc8bc6847f085411d8bb2842b08bc10a8ba2845f08e41178b92847308f411c8b84847b08f411f8f471e8a2d7a11fc00b16d908f61078b7a847708541198ba0842b08bc10a8b90845f08e41178b82847308e411d8f451e862d7211dc00b16d508e61078b78846708541148b8e842b08bc10a8b80845f08bc1198f431e822d6a119c00b16d108be1078b76845308545bf8229045e3cfc79e8b56845f002c5b24229841e2dca10ac21504523d0479f8b588453002c5b3421596ea083e5408b70801729f45b1400980122c1c005420d80122c14005420b80122c0c005420980122c04005420780122be4005400780122b9c0054005800a2ac40034205800a2abc0034203800a2ab40034003800a2aac003400180022aa400141fd80022a9c00141f980022a9400141f780022a8c00141f5950629fc54e41f3950229f454d41ef94fe2a0c54c41eb94fa2a0454b41e794ee002a0f2ca75001506fe539800a837b29bc00541bb94da002a0daca6b0015068e534800a83432954005419f945a002a0c8ca290015063e513800a82f3289400541719256002a0b5c7f7000d059e3fa800682cb1fcc00341638fe2001a0b0c7ef000d057e3f6800682b71fac003414f8fd2001a0a1c7e7000d05063dc8002827f1edc001413d8f6a000a099c7af000504be3d5800a823b1ea4005411b8f4e002a08cc637000d045e31a8006822b18cc00341138c62001a088c62f000d04363168006821718ac00341098c52001a083c627000d0406312800681ef178400140f58a72001a079c537000d03c629a800681df14cc00340ed8a62001a06fc52f000d0376296800681b714ac00340d98a52001a06bc527000d0356277800281a713b400140d189d2000a067c4e70005033627180028197138400140c989ba001a063c4db000d031626c80068187135c00340c189aa001a05fc4d3000d02f626880068177133c00340b9899a001a05bc4cb000d02d624880028167123400140af8916000a055c4850005028e2418002813f001c24080048137001c23f8004812f001c23e8004812b001c23d80048127001c23c80048123001c23b8004811f000c23a8000811b000c23880008117000c23780008113000c2368000810f000c2358000810b119c004408188ca002203fc463001101ee22a800880ef11440044075882a0022033c41300110196196800880c7091400240618486001202fc23d00090176107800080b7083400040598416000202bc20500110156101800880a704640024051822e0012027c0f70001012e07a8000809303c4000404781de0002022c0ed0001010e049800480830234002403f8116001201ec063000900ae02f8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a522f5c429152917a63508a8a8bcf107c54a45e588522a522f1c6f5151917863798a8c8bbf1be454645dd8d462a2a2edc6a515150a461488a8e8bb300043dd45d7841228ba230c0050ff108361068460815b02b454242ed85da2a42175c2eb152117561748a908ae315c4542456f8ade2a122e9c573150914ee101853a8ba322bc54745cb91562a3a108c001042116d64568a8e89bf000c26f436586ca2a4a2d9c1fd01f10a4e1498a8e852b0a54547429985322a3a2d8c2050c7116be0fc8068816302c454240a981522a12016c1f7005905ce0b98a8a86db0db4549436986d22a4a1b3c3671525105e104841682df05bc545414d829a2a220a3c147151105260a48a888297052c54445ad83fa17b22d5c67b151116a633a8a888b4f19f454445a58cee2a222d1c20d14e116860048a7a8b3b1bc4546442188422a522cdc5b1150d13c60fc84f08b2f16d454345938b562a1a254c5b3150d11a62d68a86859b16bc54342b1801211a201dc03b09522a22121c2cd05623114623820f184e30b460b8bff04850ac615885930b2e0ac45ff824318323004155851f04ca0a3c119852b05162e5c55b8b988b2f0ac46098c1717fe090a2c9cc11182e2ffc12142579c6212047194145828a2a22128c25104ae07aa2c6ca850ed214141ab458599861abc662428395161aac1414579942215de4f48b4d13c114ae2958baa886f10dc7874575886e3c32158c2b1186509961328bd68a3f147c5f2456d951a140c2b2449393c2279423e881b092515ae34f8a8a8acb2a3439286f48ac33bac5098eec84f3378413c8de28abb345c3948d188ab32a3439185f90df1155e71888eb1c65155635e819b03ea00140f945539aaa14c46a945519a4a345c5728d188a9f37844308de28a9b113c041871285c70b8c54844c189822a1a2a5ca8f05ee0a6227ec35f09fa07d20bac175151514e63c58a8a8a6f0ba457782e28a6b0fd409183c08a67191432581ee8a631e7c543452f83a60712296c1d3038a0c760d781ad03d50b6e18e8a87058314742d542ad95161884244425d85b623ac547423f8cb2196c0f7423d83ee124a11dc6550c9e07ba11cc2ad1c39013e027805d03d5085630c87230e2d002e11c852d042a08f41208c6d047e002c5ff823b180e0b041078c1a80170b04107825d183e30d40058c4e8a5b08bc64b4239995632a42968c990472326a296c24118d20c5c19082d1845e3252120c2d10a5a0ac461a824104ba3082296cc4b056230c461342b1848230745ff82438452300a120c22904763022114c2b10a5a14bc12082430a5608a2297c26517b114b628f8be68a572a1c5d384c1175114a66b080071ac5149e6ce80051b3d14966d588011b59148e5438e6b124a39b2290cee113f63b8a21bca951e1610dc78442bb9e56083479642619e66002479a425d84763034130851f04ba2faa11dc2bb0a42099411d45218a3e2fa2132cbd3151a2f5413280731509147e5f0844f17c5143e61d8c3d0bb2174c0fa450d9bb637bc6f88de11bc637545798dcc8a1307d4283c20303e513f63e3883089eb10dc21444ef8e4a1c8c1af42178002092410b44ed90d62a82275c84b10aa12d427181f510ca2a82274c4f709f613f45428a8f086a0bec10c829089c7218c2714217842e0842273c6f7151913964d4898e873b3b041ce8ec289c721a40fa44e18a7e126424944dd8a7a14fc0f74377951628541bb84dd0fba136a26ec4ab1095136e1bb81ee89b3202c2034101951a042408086f289af2a2c35084cf09ab03240fa40f3950e037407985ac899b133439983ae89a7229c54744d18dde2a32267ca8b0912041c35044cd8e6a1ce41af44cb95161e5c30d8488886f10dc54944c9884a2a5202fc2af00be0ad2263c679151113165458101021a1a7a261ca870b5e1244258c5bb03e912b62bb8a848957201c40481ee86970d341a581ea892b24945434491950e16bc06c85aa891f22a4547448d91fe24140fa448b91fe23ec48281f50d6e2a82244c69d15150e56549839501fa0da2243c11f038d121627c857089070d7c0fa87bd105d120647a88f103e911fe4ce89a3154111f649f893d03dd11ee6648cde88f32a142c185910aed11de288871888eb22c454744738fc228641cc4471866a108a1d0c3a1153d11be1d7882a88bb21bc22e446d9dea082477b441d83ea1f5c20e839888d72b840e2416b81ba05aa233c1e907b1119619c842888c738c41628e3288bf3b0476189a9135607d222ec5bf125d115e0fa84558f8e22c2229c2e31521114631f89e6889f147c543444b9c0a3862221ce79040e39ea219cf15086510e61718a9088170ce421043f188160fc44c5420b84163c7a219c20b1e390a5e14b8a8e884710d4214441d86262a421bfca8b06fe0dec0b941b183621064546422184422a4a20cc7230e3910565448679021a19da205c40b15110fc61f88a888827249425f83da882314f4278440d886a108a205c117022619d2204c915080f0b9454843e5949a0f9214bc29515d20a5a201c1f506be1fec3de882c872f3b041cb8ec2880320a45a5882687ef23cc550420b9e32082c78d43db87b62a1a1f8c101020e19d21f6c80d102a213a1f2c6210e250f7642e89ff10550f6e2d58b210b590eb61d68a8487270e4c54843d9834e070a0bbc17715150f3e3bb8a8c8777) (ReplayFast.packedGroup 6 0x193411e46ef8e361c6430a851106bd1bb630c871a8d47069c35146eb9512051c567814c8d3b2a3c10e82bf0531039e1af872d0d39039607380e5153d1b865458a1905591b7e24d823c8c9b194432681ee8dbb212c427814309ad1b6e24e823c8dab2a1428085b906ad1b1e50d83f50d89106630c84188d8b07d41af87d710a903d654785030bc603d42da46c38a221c9435fc71d165a1c62122c24515091ae654783490d4a01c414b4121805e048401646b784560842238c47115291abe07e814a808f011c02285e68d4f1e343b041a9952a11342f381ab035207aa1a4c17b02fe0daa1a3c349068e07aa352c17b02fe07ca351c1e903a6047c0e6443d887a2a4a350c54709e10c1e183890f151d1a7e12c825b03d51a761d7872b06bd19760a0813d130918c671f8e4108c60c467128e071c210aae303866f1a4618341388d350556149433a8d0f0622370c307867b1a4a14a46f6861d089634e47008e1305920c6c6e28dd91bde380c70a86831c561a2c71f868d1ca61a4419386371d26082c75283211d72098476584330c6a18e2317ce9d1d6d18b674e8eb0864b3a3473083248c5738dc72546298646389a313ce0d1c4d18967068e208c3b379c6fe461184ea3742307cdbd1ba114a66de8dd6862314a418845258a521492306cd1d1a61182e68e8d368c130c24683460799e6341a302ccf31a1909f613e8cde840f081c65c4601993e32e22aac2071965148e64f8cb28a43142476286311d5d142623686311d6511b6284846d0c5e3a3a284c5231d3d11b622e83250c5a398a22ec45b0c56393222dc4590c5238e222cc3230c4e388a191c3230c4a383a191c30b0c3a37fa185c28f0c2237a2147c2750c1e374a13ac275051e0c2c1918d8484eb09d46df428f88b20a3c3068d4888b30ea43058d3287530c643048d1e86330c243038d0886130c243028cf4861309f43008ce0858f00043ee8855101e1eea13ec22f0632332a117c207061232d2103c2c7045e32820d2c909040e1172034c1f900de0694034427b84fa219c436827b0a11080635a81930aa907fe10081fe8657116c1d442df88b20b7a075c45901d508a6114865c84cb08a461682650a42310a163c229058e0cac617443788da10da31dc46d0c7518de31b863a8d373afc76846959d7a3b42349cebf1d9d1a4675e8ece8d1f3a54755468d9d2a3aa2345ce5706511a267178e448d0b38b472246839c5e390a33fce2d1c8519f67028e1a8cf737746f946799bbe37ca33bcddf1be919d618f8dc884e334f413846739a7e09c2338cd151a5119be6898d288cdb3454695466b99d233fa331cceb1a010a2e1458cd68cbf0a2c66a400b99aa002c65f465d985a0b1a114c65d0452301232ecc011831098679182608c8b3c8413043219e463c9a18bcf211e4d09061208cbc85a3090465d428b8482002c66042438516328a120c64505a20c8418b8243048231aa322c28b194d19061458ca484c33c94130420b9e2e082a21bcf07086d18ee78284368aeb3c0c2ba46399e0215d2236cedf08d918de76e846c8a573b6c29546359db214aa28fced70a3d18ce76a851e8c633a6c291c62f1d150ca67348328864f399c19344439cca110c2918e728887110c740462f8c5a18bc72f85231cdd18be2218e7c8c5b3924315ce350c53387c313ce0b0c4b37ec30ecde50c23373c307c2751b750c7e6c6831e8637362c18d43119b120c42293cd87062114966c1830a84eb0c8c29285271b0209d46c945278a4e3682292c5251b5d09c66a882708593353c16442ab9a9a0aaa2a9cd4b055514a66a3828e8647183419185291a8a154c6ab45298a523592306cd2f0c17346c304cd050c0f33c4302ccdd0c03331c18cccb1061308bc64e42c798820992117c521045e0c641848c63187e0b1a117c22f191d1486615832b98023052119cb9904650aee5cb823284c30cac13082bb1e6109861308f3886570cac29082bb1e5d14861308f3688db11b477985211dd111b62368efc8a5714ac77885211dcd14ae2368efa8a3f147c77785211dc9147e2368ef886530ca42918e768653110c7424327864e148c73a432788863a0a192c3250a4639c2192c4431cfd0c7e18f832504ea366a192c5271b510c7e2928db686370c6c18f82751b310c7e2938da6863714946da431186220c6c13a8d968637149c6d243118a4a36ca185c30b062209d46ca43118a4e368a185c5251b6109c6138830b0aa6357a185c5291ad90b2619482c90aa63572164c5291ad50aae19382ab0aa6356a155c5291ad10a3e192828f0aa63562147c5291acd0a2e145831f0486319c188428b845e324a132c26506360c2c1648c6484cb08bc64842338556147c132828f04660a2c29544ed924a2a1a275c7210e4a1c9c39184eb0fae07d425a884f09c613b2270c533095607bc25d84e08917240c245441f952a111c20f44e58fae13922fec12b0a5d125654882f705d10e264fc838888cb0ba424a4429952a10d4232440d952a10d421441fd881a2a52087c1f709c103e60fe8131021e03e2242ca850a8612122fdc925087110460fc84108827104c54341b1834e06c20fdc53103f517de35a8193187a30ec2e385c10aaa0384542403f807e010c1594573950a15cc58b834e8beb071456c81c88be32a3437c8b190ded17b63d08009143e248c53d4427884e))) (q (ReplayFast.packedGroup 6 0x37e42f284f501522a542f281af035a2a4417a830100161a7c1718315152610b43e6400b8f6e1f0c005844f0166002c548830105ea2a542f2844f062a0b8454385110a2e2a4c21680e102721bec54f8a0f10961f8c3ee85331512074c1e981810dd6052c017835b01c5038654882e1060e2a5427a85e501c207dc18e8a0f109625cc3f189e7056608444fc880f13f60d6c1098a8908ea074c08f82d50d4a052a070c35f152a2a34507847d10961f7407081ee81670ec407482ae81531754203830d062a1a7c5438c270a22145c1af8205152610c421680eb1492117c5078a4300b2022c0fb84bb063a0d7402d8973056602cc54783ed13f2203c5448475091e0b5416780a9031102ce4f389eb0a6602cc54482cd023a04e427386fb0bfe054211ac71b0c320d7c2888a8683772a1c288861906bd054654f83d30302052a08ec11d03762a82054c03503e5016650784f501d610b42188ed3151e2a342a78db91b9a3a1c23e815108fa15840758d41085a10c41028e5b1e22381c5478e1d151a069c2ae8d0319da2ffc66d8d2d0002016402d81ef1afa0acc2f7837318c217841b78a89193601cc28281390476090c05680a918261bec6578241008600ac01d8a9f196e0a2c0f9823307a60604669866b059e0e6c1328cc3082e33943378e330a4633341f38cfb04e211ec6718ead1d32343c33a860719ee349433d8d0b1a72112c69182c90cfe34d418d868b0aa6371434685271bb21a446e08def0f5d054618e8029004a009c37d8a9f046a071c546896912fe0f9c1c7884b097e0e2c1c68151082e1bac4fd83d30bf21cac4f386610b6108d60c485e10bde044c0f787dd131506260398505015103ae54681d903a6139c2fc8a8881d31f8c1ae40e384220c72070c5ef06dd01ee61e8c3b01c2038c0f9400b860e2a4418082f5152a13d42f28711089e2a3427781af035a20dc41f84c100f620fc77684c1106e0c1c72e8a9106020bd454a84f50bca3c447038a8f034e1c4454684ef1c3a15746818ced0a9e36e46e68eff17fe3a1c66d8e471bf234b418a82e1150e309c28885170b0212fc25d835f187a32bc549842d0f9a3b4c07481390df62a7c1ce8a4908fa290c075883f1dda130441b8e07151e069c54684ef0aba340c676854f1b7237345ff8e8719b6391c69687c10f9e204400587c10f9e14cc35b8a8902420c72005c1ef0a663a646be82331d5a262c2f78a891936045c63085e103a6090c66282d10a0a22746a08cb7001633446668c131c6619ac6728ce30c1219bc3e240eb9afe123c2ec87d10a0a07bc29989f5138627ec40d8c130bde2a2464d8e99075e08cc63084e703a604840c0824302360b442aa827d1a820c74661814b196e16c41458ccf19a20d6c4b4866b19ce338c1088ead19f633dc14d8d0b1c620aaa074ca87097620fc3e48a8c80f70ec402f82af056a1a7c02d807b063a07dc01480250df62a1c28885170b0212fc1af87db152611f41588a8f151a0e2c4c58235022608dc27385e101d60b7c0ec80730a0a02c402180e905ba062444e86eb13f21f42158ca9f03e20ac40e3898b03b21f523edca870a220d7c28b883f0e221f2454647d58226139a1c5c969070a0e2c0b98181031a2a242fc85b0856307c41fc82b08fa304e441485d9007614cc54481d303021baa3e6c1370df61f2e54f83e307860f023e4c47d13ce0b1c0f785ef0b591f161388cfb19ee19d46878d0b0cf63494691844b1a7234d433f82c90aa61a2c18d85270d1a37146e086910a1a1ebe6ea87931c0637ac7658e151c023ae471486310f5d1f0e54a81a7151a13bc38e8b2d0e311ede3db8a95034e2a3454887c5151a069c17d8a8f149a1f0a3e2c5d5055229343e18a8f081a2a4a3e1c7190e4a1c8c3ddc1f506a21f5447047b989f6172a3dbc51d150d1ed63938aa08f6738a471f406b80d616ba3d8cc6101fe317a3d7cea51ca60c9c74947ad826e070a3d5c04d02411ea654882ff080e0934124831c8f47247c54345a995121e8c2d447a786be07d43ea88548f4b0bec20340cd8bea07640e980c9151207e406780cd03d61674098860308ce16cc31187128f472c8c263445794220ab2064c1d903a62a2425189f90eda115c06487c10a66131a3d0c6911d261e4c3cfcea50f373ae476547998fc2283c42a425d84ba07ca3c9c6370c6a082c31c8317086619123c7c38f153d1e1e39281f48f071c9429d478183e22a7a3b9c3b10ee30954127831c8b572a442ea8af1080d16a62d485ab03b204b40e3476f8e9a2d143b1476d89461d6a3b1c4b7142a21423adc9f90e9f20ac59f882c8e9b12dc50a884e8e9313ec2784473897e11ca39fc1a7151e1cfc398835306a22c642e887c703ea1d0639285150e311cf6543891f0e791cfe5288b1f09ea1be41a9473d950e147425f85928e732a4417d85d48e6b070c56b81c88e67125c11e47318c2a1cbe391871a8e5b0464085871a8e572a242fc87230be1115e41480c310610d4e547835306a2140c22b4729894216ec256470f86a207d43e385d08a6b0f3429a43e187c20f02386ca85121a1294384ca850a0a1ddc2b847078c7e195c2978a888e032a7c37dc1d103c6071a37cc61503611bde310851d149a1c4a21eca3f087a2a3a37ac0c70186174a076c59d01da139a379ca850b7213fc1ab46f194360fd4425464d83de) (q (ReplayFast.packedGroup 6 0x2a1c6138241153e12d4145839d0302213c3358cc30dd61e8c2fd866f19a2029401d80991c3a1a7c1388ce5182608cc4178c3b1da633ec10387cf045e343c6668d7d08f6349467186750c0e33e469c867b1a160b242258d23063634d46e285531bb2149c6f78dc11c06375470a8deb1c523804031405f951612dc3b18621055a1f74389823b0a2e2a1a021c0250016024c54a809106be069c02f8a950bca0094005809301220d7c05d80930f5202441af81a7151a2a4417d82f506020c1c547876d15262a2421681d3023e1bec0e38a8703e212d454f820903021bac01d802f10560c744fa8a0f06c2214427687a31246246c11682af089e010a05dc5d509da2a1c25a836080bf2a2c3a6876f0ec613b431087e300bd02b62f38421149e02b42d58313076209541278a8d087a02ec54682ff060e0bec54785f5019a03243a48517150d02ee5458707016502b654880ad05fe175442f80a88167188450882ad016302ec2ed40ad8122024c1af80a90e722a3c049809106be283c3b68a8903a617d454584b70e0e0ab2054c4ed06c212d454340638d1218c43458e530d1a0c9c3d0405f8e26113c15740438e3200ae39087b4804b002c0498a950f5202441af8a91149e179427a802b152a293c049809106be2a3417d82f506020c1c547876d1526009454584b70e9a1dbc3b18a1509da079c59682ad0fc61f742b582b90476030435d84fb105616d44fa848a805717542768a87096a0d82012ca8903a610b4049809106be047c37d81c7150e07c425a8a9f041206041e986eb029600ec07f882b13ea292452183610502246c26f8aa1025e046c273400b952a2a4400585ab06260bfc17d83b104aa093c3b883070352179c2108447149e2a34547843d007e017c2fa8a8b0c42284438d87130e4a07d402187c700c6261a005ca951522002c17f87a90baa101c2f3842109da00941268249035100962238a87149e2a34507843d007e1b0c0fa87d710aa212c0af816702ca12ec4c7847d152610d43dc8a8e80172a3454a800b0bce11345278421007e00ac507803f087a2a4417d8307151e009454781d903a603d454489f909f900962fa81c51516195c31080a90dc21c6c1d884bd0e4a1c9c05983bf03ea1b140df8161004a15e2015c5d509da00aa031c16b08e9017e54781d903a603d454481f513f21f1c418816508e901660fa84fd0f8e00f6586882e804b13ec23e400b801600945458a95034e2a3450a803d088e293c05486210e72175438d8713151e0c1c39284ef03ea1f1c3eb882f10a2261c4c280a302d611f406585d0807b002c5458a15152a2a340d3805f01521ce42ea8a8f00be2a5454685e5087a002c5458a15004a069c54882fb060e00f439f806300b21c643928727016607d4021885512462a1a054c061150e13bc377406389de0d7c031871880bf2a342f2843d00162a2c50a8025152202a427780610e72175402f8a8e81532a54546800b004a069c0568a95151a002c01281a701522a5454685e5087a002c5458a15004a069c54882fb060e1cfc01e8b2d00b21c72054c5d509da02a454340ad951e1ce427680a9150d0186276884f097e2a1a02fc72503ea1c9c27782fb060e02cc02181e710a901662278063056a07d447f845480871f1c0a78474807b13b454384bf109e0d7c28180f30b6900965458a95034e2a343918731149e13d40758a871516285430a86f90a2e12fc244856b0cae08ec31f86b500022a4c54486eb005e0c72005ca95034e2a340058025149e00fc01e8a0f151a1c9427781f50fae21445888a86807b1c6401e81a7151a0d7c3618a86807b00f43618a86807b283c0fa87d710a2167c5434025952a002c27685d5060e1ce454681a70bca10f402c8a95151a069c01f8a95001613b454681a711ae018400581e711ae2a542f284ed152217541d88a8d087a2a4c21681a70e4603ac102830105ea21740b884191486113c02f82af056a016c18e8029004a071c0f880e109ce17842b480730162010c0f9803d06c61baa030ca0f00c2106202cc35300b213b42ea83070e722a5454685e5087a0d4c0d381e7141e2cb452180ad0166018438e4059941e038c38c871b089e06ec02c406380c62a3a071ca8d0e4e02cc4918a8681672a3c392872103ea13f43e389f513de11d447b8aa0815b2a3c277835f0e3a018e28180dd0b6901862278059950e0abc58887e310a1002e54a81a7151a002c01f80a9150d00fe39186ec805702a4543400b949e002c2068a9280172a540d38a4f0bca002c3db8a8d035e06b477f8a911c8e37e40158a87152a069c00587b7151a00fc22787050e22145c0548a91149e2a4c02c82e1055e283c3f1885480b3293c27a80eb060e2a341b08a0f098212ec42a847d0fc6259c3ee81ef0bde0dcc1b785b1151204e40c181210dd60c7401d8211043620ba01fca95034e2a340548619036100ae2ea8407061a0c5434f8a87184e02cc22787050e22145c0548a8f149e13d4546820501d62a4c218842d01c2139c2f0856900e60624056802500560c7402d803f056607cc03180611d82016425d836081c317fc2fc8a89023e1bec0a840b3950e069c54680a90c3206c2054ca0f0d861b12005ca95034e2a3427787c3046a293c005840d1525002e3e18a950e22113c54684ef10b6217443087b7035e06b477f8a911c8e) (ReplayFast.packedGroup 6 0x1fde59c84d08feb340c2ae8d0b1a41169654484a50b491e7e31a87cf0f3d1cde76586348c7b2a343bb855887932a3439182b0877f0f241df45519a4e15446818d0a868b0d1435b4499897a18f424c823c87433b04761839d0741180e68b87371a31066654481d3028d06560ca8199153d03fe07f860315111f7e1d181f313521f7a3f9c7cf1d490ad615a8aeb05651fc65478299157e0a4a3f7c78d0e2509163b485050ae101ce03982448fbf000c0fa45d98fbe17623f6ca89029203fe07f8a928fd7153c6f547e9952a069c19d419b922a0bb20c9ccc3198a064c0cd81f2896316e42584051828a01440a344a9950e0b3458d84a888172a5421a840a8fcf04a40a246db841e309a323c5490c8e12ec36d47e5840a07d21c7ca930ac20e3a031c561015a09ac6f88e031bd6018a121c233195e2a2c5448c9b03ce090c65b8ccc8f2715843c94509815a09ac05d805f04661422345c0ad0d150c9613580ad064918ce2b0863288db08cc13580ad0176017c2368eb6888702b4221464184661902292c05f0a4909d6119805f017609d46eb452780be149a18dc05f063519d602f867485a308cc16847db8466090a103c0bb0466081a120c23304810c8e05d805f04660c8c710428f8466017c05d828e8c2302ec119805f0c21182611980bb0c110c6611980bb0631116605d805f04661162185c0bb0466017c1858dfc8aab02ec1198554875302ec11983a91a6109f611980bb04f908be11980bb045d083e11980bb041d0c2611980bb06123432331c28b0cc518a6119805f017618a231bc5610c6d10de2b084368c77158431d452b8ac214aa31ac5610c691a3e135868e8d1b09ac3464327815a0c9a194c0ad1cb20ca23eac26b1d211f3e1358e928f93150c2a281ee84431f3c1108a8e826b1da43e44131826204d40f547d18a7e195436f473b950e025425984c28e6f1cec39b81f48f9b1884508865c8f931e44329876081e71f7407945cb8b962cfc2da427b9bc209ec6f147c5897e2864425407380e62a323e1c249049a07aa174ca9105f60ba23dfc1270a5d1ee654782fb052d14de29b8a908b8330f42e08c3a8f6f2a3c704846305b91ed60f481ca8b4b1ddc2d247b1817608cc117847b04fa161465747af84f237546dc8dc08f5b158475d838d0d3618ec31a87a1841618e421987a08e2b1c5459c871284531e3436c82288f4b1fec3ff81ee8d9f1b3c546419f8e4a144438b417982f2067c4c6478f8ffa279a32fca9104960bfc17242bb86260aba145c2330cbe0aec656829b0f1e0a2a15dc2d105150a6e0f38c9884d73a1c4a08e8884672a4c62f8c61046609ac546423381fe2a2205dc23305362a1425382ba80bf017c05d8a8e815b397472d80ad0f47245454247a19e5209823c7c24304811c3e3878a8e8ee7161464d476f81a603442c9474d952a111c23846af82f61aba39fc30d05dd1cbe109869d03e51cae227851d05651ca63de87d30bb111a6234898c88af115c545437383de11f430f83728e431e9454840ab8156028c2c940c3950a16ec06184ac8e3f2a142dd84a10dda1c4658a85d28e0b16f42df8aa08ddf21c44f788308ddb1ca454246e1950e16e428885968d832a3c3e78505091d1aee54381f5096a130a355ca8b142a12fc11d86dc8cd72a1c2dc85110b35198618984ed06be02a436245ff87de0f022edc82f1062129c4fd81448823145c20845c5950a1ddc25283ac8b870c4c50a80608b632a142de8775069d15a63ba877d075d137e54484a513f214cc20a44c7942a12fc425448d9056057c414448b894e12940168129151111de3bf8777038e047c54441118b3a04442f14475806600b2080ca8d02021cba1d9ca870a3a0f6a03cc3b3151501ae03c806a88d3056c4c244558b8a170c550443b83a604ac0e344179522094c1fec31305c50fb625a8a8680b30d7c02c40639c02385c7148062807b00f441843c38a3a1c7a1dfc3c3153d0e6e0f487ac81e3036c078846887231aac0fa438f9d761a6c3c9838d9d963b341cb8ead1d690e2e3df85d88317330c0c58cc486df33346678585195e148a170ca8d0e4a140c15842df8876083216ece1105ab389471d42b1951a178459185e284cb0d7c27784768453145c389420f8452083c13242ab8b860eba14dc2bb007608ca11bcdc11ba908d666186c1198908b6544811f0375086e1d7874e84272a3c03882c3052d079e66181831989076671882d51c6506ee54481f30d4a00d601a86ea83130314263417190be1dba0b5ca8b0c2e263408b85da82a33a8475a40b381662a2a097c3170c8902c654582ad0c4202c208eccc30d7a331208dccef19ed042642f876c81bb38c42468e3281af037406b85b481eb1c64084871281e71f042ec40eb87fa2a2a074c255049e07aa071c84f168a2142070c4b5109d03360e9811f038d032e546872301d5032666186b5198902ee6be82211afd02b672d83071cb9017e6be87cf1afd010e1c8878e804b075c0e88a9e80172a4454a800b015a2a54548802506261dca012c00b01262a54048835f034e3bfc7438cdb1bf200947898043088e11042228ead141e158405485d500be024c3d4809106be153c6e681a7151a15746dc8d0319da06bc0d68a9117fe391c69682fb05ea0c041838a8f1c0e39743b68a931d322a2464d87b103a6047c1218d410df6)))) (q (q (ReplayFast.packedGroup 6 0x10ca4d1cdf71c01267e4a48ce4933b2524671499b9bee380a4ccc3ab076a2a3428286c90ed222dc3fe8a91076e283c43a83b0932b1f5c4ca86c4932f277c4ed8760932b2c44428458b8b0e162c4254993923e12d43d3499188fa187c4c2498186be038a4bec91f0976212a4bdc4a1093607d423e846892e313ac3eb8b1112362144432802a92df2a5421684410bc925b621a896986da0dc42f248e38942238c0714965952a1794571842092c71504258857a92bf05841dd47878e461e1a2d9c0fb0b6521865268860916f178c2f8843d116d0c2e07f859c80ef2a4c54a842d0bca01dc1b6428f929237dc5ff828f0c3a204c18547a192ae18ec3d0495d895e1cca4adc6070c17182c2934959951200e454480fb07ae0512116ca8903a627ec54986af0459204e4098dcc92af3c445278f128cc7252467286628aa334442a84955951a216442f835f09fe254e1dd895186ae2c2c1a7494f889e165a4a6c447149e2182092c657024a2a2a1ddc59d0776178a4a5ca8f0f8e24924a4ccd90d9e336a4a3ca95086a10824a2ca9105fe101a4a1ca95089a240654a89010bcd24ee3c88a86921738fc48549398fe63ae2228c9f908a124de3298578810718342924069810601a249ac6250c5524ce3eb885092630adc56482b8925f2ffc2c28a890326007c410492d81fa0522495cbff150e309c2e0822e92532ffc36d4425889a1092493c77b1bb12496547890d0a0a134a489c4350672102c57185e4921721043cf490795220bec2ea4903900620140f7490195f6132213fc27f05711b4e36886d303dd23f6367842089170c4c24540f9868e03e247dc6590b5923de4c58b4913190b9e17a82e68def1e5c37b485385e6214a3f3ca89005e1f9a3f2c2cf11fe1f9247ac03b007220ba479cdef0a1a37846f1886d1b82219c30188f18a4e348469a48ef8dae3a82475c7b70dad239e31089909103159444044438f9e110c119805f0176116c72845278f9e149a18fc7cf063d14963e7852485931f3c16446738f9e19ca138c7cf04e10a3e3e7828e8c231f3c308430b8f9e0c2a3f2c7e503e517a632987910bd1239650789ea91c7178c2ce856f01720eea46ec7d5071e3a8474c48db83d2070a46bc7970c42144438a404185720104157448b85ee0bba026c04d091523562528a8887db0d841f686c4919b17cc3f648cb8a821da43b048c1811e023454584bf10fd22fe2ab8e1c823734942a8855d023522f654684ef0be1128e1af84fd09461d3a267ca8b097e1e44267486d9bc221b46f1473d8e7a1e5c54348b986ea3ab2316cec91d3218b22e5cec11d8626ac2e548b786ca03fe07f8a8c916b025404d870e9067077c2ce44b9897220ca458c61f0b591c9e52187270e2d1f3e6a181df1a8109063e78241115e32da120c24119a122be6618cc5195e2b7c65645cb9d82172c76148ad8a8a1b7a2e3c5c70b9a07d2455ca850a822a1a454c4bb03dd229e177830105ea2a7a197ca85065e07aa451c5470a9207ba27cc18102fa2a7a278c4f909e1228655087271466178a44ec4ed076122664f58b3113c1225609b81cc912738547658e291d7238fc42087f291232a4418988349117326c3008a89199a333c0f38cad0a4522160e9846b88d6071a41aca91048e20d2441ca490b4115b62b68881822207d21f0ca4f088e26121e3c3c707c121fe545823b091121f654584bf106521ee28887fd0cc121d639287230cc121ce29881e90e3121ae71d8e3d0aae387431243f791de0fda434ca11072218fc35448618c4228444c2410f8116043a24cc4ab0931214e17e8a9e906b0bdc17646718ce22a12419ca8b0f2e0ab2338c5010b7212b21d9ca87123e0eca087c533021d19b6338866d1a2e34646878ae51a05209e41684350bd5037e2e980df0ae11a3e6138bff041d039e361836106be039c30c871b12e625c41cc468d906a2a52345c68b0d1d0ca6194868e8aa70ca434645278aa6149a168c2d119a11f3e1208cd28d1f1f3c34747d58f9e3a9a22ec4431c6e394218fc32500be02ec119845c86370c6c02f831f1b951dfe18d8dc68ef70c6c6e2444388861f52193ce55064d03ae51080ea83bf1dec546877f03be2a123bdca890ef62a3209ac54102691fee4198a8c8d5f1abc544473b81261cea079c7fb01e51f7e5488313048e0baa23bc76908ed0186189806081530c4c05447078ca61c1a3c2c5410f0a16f416646a18da613ec3504423952a25042118a928fa320143e84643811e209a2e5c3a50fbd0cde2e58a8e84570cdc11582168a171b442f986430b5913ce369850b09e61a821b7c36f0c031904300484d8a621e340e3484793f21232422c4ed0ba9210e250882e9083394c193483f897e122241ec941084120ee026802c907327e425288288fa312e43e8483788d207d22d1ca390b4520d621085af105920ce2f787230bbd20c641381ee905b0cfc1a081ea8fef2a343fb859c904f023404486cb06e5208e345868c904308bc13e847b03ce32b240fce3b0daf1f547278442831b330c0c68cc48d5b2a141ab8b0909590e46356839080431b6436b81ee803f008400f807b150a170454348179bc221846f148139bc22bcc6f1462b8c560c92408c4bf109d203e32c893f13c10536544814d1572052a406c71910172ca438b443d887a2a32144ca0f05111fe6093812903d5) (q (ReplayFast.packedGroup 6 0xb9c0e181c70d9e032c170866108710b9e54883f307c6131c17388fd00ee1b6a263c5310015127e07f85f085070a0c0328a8515160da43cb8a868507283c545863f07721b3c0e18531076a0edc5488a8d05061b3c4a18a9285071b2c366890305050f3e1fa86c7096a0d7c1b0438b95160e440fa85a9016e17721bcc6cb0d9a07ba141ca8b050610e42f38a870cc2293c46b436f91d20cda1b4c3b50ffa002a173c30d05cd0cf6255897c818f244c54a4055838601540e24065951a019454480c70c8614141db89c3150e13742e283b7018e270c0328a8913f2156c32f83808287170c0a184c68617127c2dd8572830f1f4c1c5412f8c3616b2063c06515120f3c4868065151204bc31f83ab076a2a34282833d0d9e22dc1db81870312031c1db863f061610e2063c621018e1e1c4d487d7141e262c4c389d313aa270452485a312e22a1a185ca870f2e12fc209870306f106261b68369087a0c2a0c3ca91062610e2097c90d07560ed41db83b9151617fc1fa83e3151a141419e86cf116e019403b84e5018e1e1c002812f087a1a9c374836d008a014c4d48103074e0cac082412f87560ed41db83b9151617fc1fa8a8d0a0a0cf436788b70ada019454a8a9109ca031c3c387d70e4a2a24549845f0c7a037464c87db0482198c4cf8ced19f619b46818d0f0aba349433980771d32190c6e68ead07e60f8c6578e471dfe283c2ce80ff06ca10d42188e07025e0584198835111922024269815f10a904be70e812f07560ed41db83b90bfe2a3436788b70f0e167407f836913521f5c5078d2d03122cb430889d3131504be69c82c906360b8c186868f153e0dbc291899d19ee1fd469a85270efe376433b844b0cfe208c348812f0a4a1834303847b1986061c66244e5951a0eac1da8505067a1b3c45b872500ca2a2431e83b7077217fc50789df13ae272425189450e12127c33287870fee10f42f2836d149e13922b6ca95034e0cf648683b50842019454485e71526251c19e8a4f087a271c31f8a0f0ada21f45434499810e12624e3c33d076a2a2c5498947084210f42f38a4f121a15b60328a89151a14143fb85f9076a0eac07f836907ea283c4f48a8709621f5c27289d5078e05940af84d283132a3436481890fae15b20c4c3b507561fdc07f8369151a283c36488b70ada26a4272898713a61bf43b040c795120edc24f81890af6271c17180c7017213b41b0433d951a141454a83b507560cf43fb80ff06d20dc42f344f18db213c20c4ca89093e06242bd49f18a62070a4f4c4a50af526ce65689b315151aae2768a87151608ec25f87970826132c28884ab0d55272e05f83569387245420346b7952a111c35b89b9863a179a430c7e110c113c628d84f0936f13b433549b38aaa26ca032c065152526d60ec81f3059f38c41678e32936711ec3b9831e8d7724842d0466b8cd61aea35ec0950d7504be6e68dc30a1a37544cd87eb1c2a04ba0adc15b078d1ad635a86bd03e926c604d80970962165c588866a935f2c742cb412f9c52268c71f8e11025d2666526828892ab1d3c25084fc92a724345468505075a1284088895312aa1f1c1e3814f1165265648d884e93231df43ba8aa08ad315a440d83ac83c326540fa41cf839e07840e5406580ca2a424abc9a50c3921ee4c881ee90e703fc0a543ed893615c2187c35f07d9019654a830f034e2a3436783b7141e255c4d783b507720edc4cc830f0d9e2a540d38a0f07c60fcc4108a8712de1ff4546806512de2a5452785eb08622a7c18683b080cb101c1d8806510ea2a7c0ea884d10e600fc43d487390e61c643c681c6935f2a1c43fca8b0c421ff42fd8797097e0e6436183610fba0d7c43f89ad8a2e10624abc3b706260ec24a4c03f04c90f1e4288b1110a90c3e1da890d13320eac1db83b9141e10842f3843d151a14142978735038a14c40ef89490772071439a8055152a0ed421085e700fe10c421683b7078e2a7c18783b092931ff44a18a4f0fee25245438a8b075a235c2fd84bf094213143624949838a077c0aa8a870b8a0eb425387ec925f073c0f181ca91bb12ec36f44118d9a104219ec43d067a0dc41b6486790ce07d2410c1cf03c6071a21fca95085a10fc2f2405f8c56017c3e7c4631c0d1ec63928723005621940fa47ad897a1b7a316cead1d6a18b2097ce25108238ec3f986d71d723a847658eb50c763b1c105852b025e18e631c84328f2710b436dc431153d1a9e21e83648c231a9c543456192922ffc6088a85150e309c2e0861088b72524497444397fe1b6a192c95711b90c7e4a48bff104108ce6fb894917fe110a05dcdf717fe252418f405f9bee2ffc4a487cf064a017c05d823308b6392a1c7c957071d14864ab87ac80c737dc4ab80628a3f25245ff87b08a13255c3c9426b92922ffc6fb87cf0a1102b66fb894917fe1f3c2b0823304d602b402f80bb0a42147a236cdf712922ffc3e7846c8c3b37dc30e427592922ffc3e782748cfb37dc33e444b9bee112a103cbff040d0c8e6fb8bff12921f3c19149a597fe2524308460997fe2524304431997fe252418c44599bee25245ff87cf08b115565ff855487532ffc4a483a884fb2ffc4a4827c845f2ffc117420f97fe083a23dc94908f50c264a48bff06110a2e4a4828b19d23402314cdf712922ffc3e786288417255c105443392ae) (ReplayFast.packedGroup 6 0x37542948dcd04ee36e2504c6c30a6211da40bca8d0aba33b422f8e991c8e387413acc9b0fb609044cf8cfb182224a4445899d19ee154469c82c90efe198c336867306363b4c61381ab0c0e18342928dc30a1a376c4cd86770cfa153c1c58063047632bc13a43a98752250c54943a9951a283c5038ced1c8e3874544811f1dfe326c3ed8241133e33ec60889291116267467b85511a5a34e416487f51a6a149c3bf8d0303ce2a142ae85c1121a1c7c331866d0ce60c6c7568ed30e6a07140b381df0752309c37988170a4a117c33c8dc30a1a376c13a899b0cfa2822509c6cb1162187c2f78469033e07d2504ce9900c5281e43e8a8b151a2a14282841101e608ea502c87d151603cc11d46e9949e2402308ca8d141e2a247238ced1a5a3b4c2bb8125152a3bfc50286110d9e069c3fe89eb1d32326c3ed8241133e33ec494888b133a33dc2a88d3905921fd469a85270efe340c54481e70aba2a14486871f0cc619b4339831b0a0a3ab470e8c270356181c30685251b8614346ed899b0cee19f43748e991a06157454285c118223ab470e81df08ee21340b386c304ea117c50346e98ae21bcc412881b08be1ba2308c61112862a4a308ca89141e15dc0928a8d19da34b4542890d0e3e28140f38eff0aba17047238c9b0fb60904331899f19f619b460889291116267467b85510ce634e4164831b1d5a38747698d030fea34d4293877f1d321cd40e2816703be0ea461386f3102e149422f86791b8614346ed82750c211ba66dc8de30dd1281e2a780628c23266c3084a058aee2a142828411151603cc11d47fb8d8a0e2c3fd81ee914322845464a03896225ec394861f03dd244e64d89131511141e7608ec308be0e941d18506940327bc55048b3800a171a13bc26f04ee11d44e5415b8fae056c4c7415f8fae0f1c0b2815f116506ae6088a8519362a245438c270b820c7a0d4ca95128606a40d5804e93ff2a540d3890085bb0b7436b40ed82fa03b24fec7d51d710cae18982470655063e7608ec3134e063c55049f78a822a1a4f9c02b123613aa4f4c039019a05540cc49d5905a251a207c525081e1a9c30649cb835e0c74416822690e7077c3fb445b9822326c439847b000a116a13dcec11d8626ac1d2827a842f20b410b48679bc2378c4368866938f08ec4d8c7dd0f8914b6000852c934b3ae419387f292ab272c2b841fb82aa07ea4a2cc9b15122a2c65781e70f351fae3f589a2918337543e942d38c362302165ce311c660b2c1698a9e83ff37342a781fe82cf32bc0b48cac82b7059c0ad491388f60c7c2fb8cc291fb08ec2bb48fb83c62a7a45bcd390591214e172882110a521fe666899c90e730445428c9b151211ec18f80c90a1d08061008cc48fcb0c3417a85d48fa737ac4d147cf807206623d0c2050b8d1e6e291847a80831a9402084f887fb0ff45484311862238ea0cace311c6626d416982cb03290dce48683728e07279c59b89ea874f0e9c76146e98a52018a36dc47b19f11b1e19486d706491a9e23d86068c2721f454345a99c6238cc0ec85a88c2319f403146098a2226c22eec575086517666e18dd48b5324143f244db951608ec26d45a78c0e020a2b9cdeb1346384206bca870b72035c2cb44f3816205aa0fdc085141e07ea1d4cd0318222a145438c2709e617041d4860d0aba33ba207ccc3198a064c10186b4880b3874687811b1a720b243bd8d0b1a4219e46ec8d351bde149c4cd8dc10cfa07fe6ea806283f701d402b840503f607fc207456d800a143a267c7f31dfe133a2adcd350a4d146623d8cf91a1513ce6088a85150e309c2e0860889cb38a434486311046210434887f3099f3ae476586350f41131e71486d70d1218c442083290649089e113821080831104020416b82d620da248c6910fe60f3e3cd8508874f0e8c1d281f286e70d7c4aa42e585ca2a42173ce131c4a21ac3e78e3a81db076c0a3405385ce0fcc1f18053152a019454283b507560edc1dc8a0f15221ff417184ed061a2a1c1c583a70f1a2a3436486c3079e186401f84191526293c28b896f01da179411f8431153e13e40ed8373028e052c01d80ff083a24fc47d441d914607bc25d823c86e71ff43238372874f0b9c1c58a91076e01945428a9505c6014c1da8a0f089a2a3436486a301d90e2e49e80f2822b178c2f081df10e503b65468a870ffa2a2432489f90ece191c08a866109e607bc2f985e5087a03b21bbc5ef0c2623ea08ac5f90ece10542d3849d022a1b4c2f843698bf217c2195c2ff05dd0b9e0298a8b0ca60edc50782e3082e13b454384bf099e1e442f482e70a8e15241bb42e789da0b3424880c509da1072141ca3914662a8213cc1ef027714643504105934a0a3c30e82791b71014e0298a8900ca2a141da83b908761ff429786cf098d040e307861c81971f042ec4067952210e4543831310fd014e02980cb152a019454283b507560edc1dc8a0f15221ff437d8a8d0d4e2a4c07f82e70386071c36781df0be221d421c40539516032c21e8a9500ca2a141da83ab0772283c54686a716320db407f805300ce040c1da80cb00ca2a142988369087a1b3c2104103838610ec0e3813b0d9e077c08186210ab217c4082872506560a0c00289a900ee0e9a141ca8b0c7e27e41c540cb85062a540328a85076a0eac1db83b9141e2a4437d8a930ffa))) (q (ReplayFast.packedGroup 6 0x18cc1058575064210cc130427780b60dec3f48a9100b60dd41bd8a8d1512283c54382771522016c1bd8447143e179a13bc7fd071609dc1f383f9023e0a040e9852f109a1b3c005428195122a3454387fd071609dc64d87db0482198c4cf8ced19f619b469682711a06343c2ae8d251a720b2418d868f1116267467b87f51a6a149c3bf854f0cf237346ec8def133619f470e8ed30356181c30685251b8637546f589a31c2e38a4344863115263a64106842d0862154c72388410fe60b1c08f853710420a02163cdb90c1e187417386d71d423bfc1c74281861a2a7a13bca8b10fa1e5c11d84fb0d9a10440058a8484eb111c2f381ad035e1f0c23a86b6841b0834549423d828e1fb4439420d86da2b3c1b3418f91de0e3a02dca9500b611344ff8a9282d713b4330815506ee22a41b0415590360d7c1bb841c816703a41fe405b950e05ac0aa8a5f14ba2a343648a910ffa1e340f2818f08fa016c27683130419016e546816b0f1a1b2436180b315221ff40aa8b3703ca063c23e893d127e228c4ae81f7137a2a4c17182670a6e13f401f8419149e1ba4227805b063908b61078c9b1512251418f815d18260294375420d8976039a0c7ca8d02d61e3436486c303ca055459b8a910ffa283c381818f09da0c4c33082c706ee10740f7881b0146213a0c7ca8d02d633b454880b302aa08345448a9303ba3ab42ea82e90a6e0bd47038db9047a373464d87db0482198c4cf8cfb0cda340c687855d1a4a19cc33a854f0cf6112c4f7878d0d921b0c7238eff14be297450787fd1d322a4c70e8ed30ebe063c544811f03b20b3c116418f84ea3b04761845f031e269c42f84b50502001c1e3894f07421f8c03f82ae84eb19fc41186910a123b2c75c87f3108238fc7148e15133637bc6ec877b059234ec3fa8cf7133a222c221423d95262a241ff83e903ba074c08f8a1f1202073422088fa831f117c0c7885f096a2652106cb37141e184a0aac155150d016e02d82ae83bb0f54218830103ba08320aac275151a02cc54887fd141e05ac40786c915262a243c681e50d8609dc4a0893d08fa25bc451823f03ee047c0e989e5092627ec0fb87fd15120c4c1ff83e9143e1ba40e6815503c606640a588a7007603ec127823d03d612bc03583a9000a08b2249c4bb0e66124c1e381e112e600fa13bca8d02d60794507857701e608fa13aca0f02d62a2c329861283cb145c350416b81662a345448a0f03a605ac0f286cf0d9a14bc39a85f508fa04942988a8b097a0ab20f2c16b128202cc3fe8a8903ca0334298800a83cb1ff45438a8b12821e5c005416b951202cc54681e50d9e2a4c4a18a930d9e14bc0e985f515161cd42988125141e188413a86e90e2a05ac2888a8683cb2a2405981d303ca047c2fa80cd110a14c454a81af0ffa2a4c094882d001507960f28a951526069c4a141fb88be3a6424841e5950e2a340598a950ffa2a2c5448a0f0f2e07945498129035e2a2c3cb882d001504a654481d3025200bc0fd41e58c42079454941fb8dd607ec0e341e584ea1ba438d872503c909d60e9852f0bea049405841e5807e20da0afc43d086a257a07bc7870dfe1bf423440b381662a1450780f70ebe15143ae8543020103de5468a8501661da4282890d0ae2126c07b847d08222a1a07bc0b3141e2a4407b8a86820311f42bb40f7952a03dc0d38943152503de5468a85121a16343b486f30a0a15c42508a9309361b2454a84110f1a03dc50f87fd12a61c0c3fd8a33147227bc491870481ef2a34208849b1202293c01f87fd140502ce54281e5016624f449f84dd150d02ce54381e51a5a2a4450780b30d9e2a1429e8a89151a243454a8eff0ffa069c50f838b09ba187c30880f7146628e450281e702021b0c3c485950b321e740af4101951a2a1448680f71466187c67689291116267467b87f51a6a149c68185c10a0a3ab440b8a1313ce16b452485690bde0782059ca89141e2a3454287350a62141448687fd01662a54226827681670404059843d0992293c13a83a90d9603cc26e4101950a1ff439a8531151a14144868a0f0166040436580f309b9040654685050d862a4c4808a4f020209d40fa415f875e213a07bca8d0a0a057c5468787110217842f780f703ea282443e4611950a141448680930122128442f84b50cc20eb41b085370efa1dd42c8891b12460dcc3938a0087531b0c01f81f481671cd42988a8509420eb40ef81c50bea0494059427588d21ca430f84dc83cb2a1c67689291116267467b8d2d151a07944a087e90fea34d4293855d1a063a6477f893f1c8e2a14282890d1d5a3874544871f0b82104423e89030fa2126c545867103ce117c13a88dc83cb0794543427792022a4a0f2ceff151a283c5448611152a0ea43fe8c9b0fb609044cf8ced19f624a4445899d19ee15446968d390592069c3fa8d350a4e1dfc68186cf140e047c2ae8a85121a1c7c72386630cda19cc18d8ead1da607946968a8d19da24a4445899d19ee2a541d481a70fea34d42938d030d9e2a245078a0703ce2a1428284110b82243438f8ead102e282437941e593ce27d45498e9904ee2a14282845f0b721bcc28887250a7623e4361877503ca063a13bc2770a4a183430381aa943f0c4c3b88438942f2c6c10a42779b8609dc2868ddb133619dc33e42779c3a370c6ed854f00c6) (q (ReplayFast.packedGroup 6 0xf7c544812b15260f3419c834500ca2a1421d81dd119600bc0cc805700860bd439f411182222a321dcc35f096d065e2a98e250d221dd2078c0f100a506563c586c9106d03c60788065150903c6549833915120f3454888dd07d60f7c5458a1b03ba0edc1dc87fd05c60184276830d10b2010c54384bf032a2a1c5458a8d0d92194c3c885e909ae065c28180f10229065621d852f0a62229a01aca89136a065401a48dd887a25a2465c31d0a5d22d628b859288e7247c23948b3897a22b2454c35f03c1229e367800a910b1d04442436f8a060dba449c3af11e91b161af86c5096a0d82193ce3b064d1d96173832686af1d941ab488b8efe376225bc4b710a104462828769022120de30a8723106d22161af87a7096e038a439cb1f0e39131e30e86c705ce131a0e6c31d03a60732436c6c90f0e17c23fbc5050ed21fda302c60504bd213e3108468862f0c5c32248378e3a2c7c39848278fea156a2e3cc3d0b8e30ea40bc6b10d662a823fdca870a3a247c055841c8fdf2a14486849b03950dee1c1837b0bcd1f6657f84208f6f13ac38c47b5841e148a3d0cdd90f2737bc35b4785823e1ed2072cc3d01ca30ea3bac5091c76269476547498d92232a307c4470bcd180e3e983ed10da183c30180828e672a1c25f87970765169e5468ced0aba169a393cdb90dd91bfe3638e2889cb1b1c272404380862a4a37ece2b1c7d1bce52586ba8ddb14a42a787d285033b1c14045d19632174236fce2b121513c62a184f084030804661440f881e183a36cca91062610e2304ca1f152103e63048a86802706b400980f886ef24fc36883768ce71ffc29f88dc863719cc18d427184e20c6a33ac6730ce91b4e13886748643082c190431784160c5a33ec99b0cf91b1e4cd8e168d6f266c70a42d185a2267a120c241133d0b2669d82c88d57333c4ce448b848e122a350c9d5152902ce0598a90822b0ac408a4671904e2a52155c65b055516c62d88a908cc70a14548430b86162a1224cc089093110962128a948c8f027c45a45e98bd22a2a087c087021d17fe1998123079a17fa261c77d0985104627b84108c672544542460d8ffe191a292c785150d0b9e17387b68a27210471287f3031f38ec0c744cd95220ff412a860c88af11f4292412982522a32155ca8b097a1e2c22b412980b604a450786330ce2297452f8a8707161f843fe891f078e25f409d86631096217c369847d06ee264c1a885130a061334470853b14820aaa338c63300b604a41c587e10ffa283c4078a870cc725f413c463384de0ff2230c7c708c221c4437802a8a3708fc48189e487cb1b6428d878b07c9184630f85ac80f730f461d88b300f5183612781a88b630bec2d545ad8a3a1fba0fdcead03f50fa671d884107d1168e30f89988b37146c3a443a7874e3b0226ec9a11d85130e48885a288ff1e2c216c6c90ec109de690860a828b051454842458d2237bc284899b1125072e1228a8482532a2413b81cb02521a8c54a4129952a2a240e581d304ee047c543852f109a2a4c0d786cf025220b43fe800a83972a5413b81cb1512047c23341cb952a016c13b8a91085a072a221ca4d0c3223dc08c871683972a145448941151a141449e893f121a047c5078a8709ba104438f847d03ee126c19e83ad095a19c40ef81cb141e2a1c49f8505082211f419e849b120624f426e851d149a2434298859b0e2a162430c86df09861c3c4df87c7112220a20e5c1cb063a1dc4113442d95222a2413b811f00b6283c5468a850a0a29344868a870a3a1044221853f0a4a187c365819f0e2a0854298897b0859110e5428505150e104428e8a4d121a1c7c221853101ee16b429281f709360cf41d681df1526072c3b889ca88872a144868a870e3e1414208851d149a1c542cd861f0c32248448c89030a4a032c24d83ad0b62110c3be847e8b5b187c365871688ff1f6423f898e8b372a1c28e8a4d0e2a166c30c84b106a21f644704599905a108219ec7e1067915d621a84208ad3144c29d44c3950e12c44d784c28a4f2a4c21a883c879f1a441e745259206032c0f74427921a27d421344af88f618121f4c6d707d1109e3be85a285ab13b429b42779516016c13b89410fd22a340fe8a8684ef2a2c31089988487210436341fd949a14743cb86210e29016e02d8a9483cb0b54193405b84ee2a343648a8703fa2a2425786a300b505260a58ab3029105560ef86ea80b72a3402d827715221ff421384af07f605520b5c243133905563c681e5141e0e141c582af0f1a1b0c381815502d6260c1e342af92f225d44a483c682d71e34223870302d6055415783c7089e25fc38a452180761d3a257c427141e21f2249c88b1339109e13b8a8d03ca0e2c11f43ed9bda268a1f4cea10faa1482175c26f07f907f654a8a8d00b609dc54982eb150a24343b48505088e0fa436786d103fa109c21e848f0f821b4c3e483ec87d309dc02d8a9305d6111c5438a85121a2a343b485050a821bb44a8815f0bd5010e02183e885d70cd454a427784ee2a5212fc55d1a41051617b82ea808b2a4454482ff00720b9412f87c3008a051223ac7c308e9110e25884dd095910ce28b86aa885b11dc1d642d395161e5c16943ff950e1e5c20942b985721cac27683da87d31e4c106436d881a381a1b3c47b12263312163cc3d18761e8403d4281886e) (ReplayFast.packedGroup 6 0x15a005ca89023e074c2978a870d9e21343fe800a815f2a4c057827304de0ec2057c7fd00a602bc43b8879149a1f8443d897d150d02be6968a8900ae079c64d8a950d1e180443f8d030fb6090467e8d0f023622dc5468ced19ee1fd42ad877f015e36e46e0850d0a9e37346ea87d30d8e0a2c336831b1bb619dc33e8e471c3a38a43448eff016a3b4c078840f128a05a406681aa816b2a4408f83e307e601941da841f150a25bc18681dd0e0102be0578e9900a62a545448057023e0c4454280651da612e44e880b510ee21e42d181ef067a2a1a05aca8903ce326c347860110fe340c3ed824119fa343c08d828b0cda34b445b831b151a33b467b87f50ab61dfc2a786791b9a37646f7867d1dfe276408f83110aba3ab470e8063150e06ac2078dc31baa0b5413a40af95122a540298057023e0c445428065015e09cc29b40af815e3a646968a8903ce326c347860110fe340c3ed824119fa343c08d88b7151a33b467b87f50ab61dfc145866d063637346ec86771da6047c188855d1d5a391c70e8a870356103c6e1850d1baa19f477f815504f615843fe82d4815f21dc43c8a4d0fc221ec05a80af109613b429b44b984e614da16accaf00ce034c16a89c680cf2a1448680668647020c2ae8a8c80bf0c8c02f427595222a241eb84b91c8e34b40f38c9b0a9e1f4c3638e290d1218c44208329064a1b5c173861d0ac23734189853682ab370c2868dd50cfa055427241599b721bb43d886c705ce38a436b86890c623a8441188410fe60e3a029c053025105562a787d280cf1c7c0aa4033952a111c5468a89023e2a4c19a83d7120208ac46e827509721b3c18e8159150a00cc282806682ab2a24283845f02fe00dc0aa86d484f73a645498ead07da1b1c71486890c6209ea25ec54f0c3912e6544811f13d111a64a2840e855b36e42a78dc11bde19f40ff42439c3a36e407886ed0dfe1a12078cdb90dda1ec436382e71c5218c412140d58f9e2a22033c6eb0fda20ca031cdcd1a06326c3ed824119fa343c08d828b0cda34b445b831b0cf62a346768cf70fea156c3bf8dd91bde19f47238e1d00c6375426b8dc280af019c02b86c91519015e078805700ce2a2454586cf114e035450e8621151a1b2c15686cf01aa2874310823b0cba1ba454942ad855a2a4c4808a4f0cba12f40f7445b89722a2a033c06715162874329861281632a2c31080b1044f1c4c234871a80cf019c5458a1d10fa2a1a08ec24f044d019e5458a1d01e232b45448657152a1cfc76986550c9e0cc477f80670622116a033ca8b195a03c439f8ed3023a2a345458a1d04de019a22dca870356326c3ed8cb7184e083c29186ab1a06090467e8d0f02360a2c3368d2d116e0c6c3cb8a911c3a391c5468ced0aba1b0c67b87f50ab61dfc2078dc30a1a376c33b867d08b6091c36c445b99da326c6e68dd51b9a2a1c3fe854f01921f4c2b084c686231ea4297411d823a1e5c543411d8ffa195432783311c3a3bfc5438c27097e0c44276876f138d0326064811d11510c466dc8d2d1a06326c3ed824105162a342ae866f0da6153c6e6867b19da33ec6878d25116e1dec6ec8def0cfa391c65b820f0a461aac67b87f50ab637046ea87d30d8e38a4344863110820ca419286d705ce1ec4207847b08b6032408e873901ba0c423d8cdcd0a9e040a39fca8d151628741db806689af06ac207446981b611a2075c8630f61015e545805701d62a1c329887c883f0edc171437b9296135a02bc0570d9e0dea1b3c6cf12022a4a15cc9011525015e15c8a8500ae2a541b3833515250d9e3d4841e80af391c64d87db195a32dc49485230d56340c1208cfd1a1e046c145866d1a5a22dc18d8db90ef6153c33c8a9101e22a540758a8b15120bac6e68dd91bde19f43fe8367076e015a1b3ced31dfe2a34676855d19ee1fd42ad8dc11baa1f4c36386f11c3a38a43188e9906e21a2442085530fe6381c1c78e111d4238941b386d68de3232446988cf11a20e1442a436786ce38ec04f809501b9169e17f87de842306bc0d6831d0f86084215cc2b915250e16277880b0b4d0ae60788a9505722a340758a8b0ffa232446984471202233c46886090b4e215459486f085732a5419a873f1a5a2a2454a8a91151603ac0328a8d19da326c3ed8cad196e309c10785230d5633dc3fa855b150e12fc2238e470a9e24040d681af0aba340c1208cfb1a1e3494145866f116e0c6c1b88e071d323bfc7698dcd057236e43e18066857338746818d0f1a4a22dc3bf8679089637646f786b71c521a1441187971b8237543e983851c2218c415c8e2510821fcc1c78ea10dae38ec1b388ff1c65229e2988734910b111c30489008de313bc38b447399ee1fd2078c0f10de22a2c2398a868de309bc37848378ffa0dca2ebc113021a175a1b8ca93066a10d4238837104191dd6549833512d90db654a83351c563844223836c8b4f20dc4424469931a11a439681f484f7208c42087f3064a3ae436b869b05ce142430e827b1d9503c602d80f11529103e68185a686cf38ec43582cf081e1872190ca87184e0d9a130c32104c11cfe304860e8de309cc17145e981e20fbc02944d7950a2a343b486c91102217c47144b7950a0eb425081e08877130437843eb8d9214743c683c709de1c621efc25911950d1654687230d9617bc2f0405787d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea430740af951a283c0058085150e1e34057887710f21474526823f0e2a187c19889030ff502be67682eb1512015c0f38c9b184e083c300887f1a061f6c1208cfd1a1e046c145866d19ee1fd4164831b150e391c54a8085000e1ff470e8a0f00161e3436486c30aba3bfc74c8a931da637342a7867b015e36e43bd8dd91bde19f405a8067017e13b406940bf9b9a2a240f38c9b184e083c300887f0fb6090467e8d0f02360b246dc877b1bb20a2c336831b0a9e19ec70e855d1d5a2a1c50786c501260ddc22f82ad0c16047c0e98607128a05743e284bf028e04f405f41159c8e340c67686070c1637046ea87d30d8e1a0c41186910a123b2c75c87f3108238fc7158e110e72381a069ce471d5a3a645498a89023e074c39c801b0baa1abc70389b50d6e19fc71488231c7e21043f983251d721b5c34d8e3b0a1238947658e11074e1f4c00f8dd5045a256c6e040bf80761932033c6c90f1a152423e870313ea27bc03389231236164401586be80cf1e3436486c300ce1b142c78377073204f445140b5950e1b0c06880d30832019c1af892312362c440f085970b9202fc3a789f513de00ac5508a430e3102be05784ed0a6d02be3fe878d0d921b0c362803f0f521ba2042ca95000e014c3ba805707f62a3402d8a87123e1474507800b0f1a2a4c3fe86c9066a23741b7806788321b12031ca870f1a19aa021c2f5061a1752003c3ab1526019454280570ffa0ed4507800b151a1b2454a85e907e60f8c56d8a8900ee2a440ee841f150e1e343618875061a198427c8a9f0126027c01f800703b6290c5248a4f0dd6052c27a80ff022a21b444788890ed6224a019c8d10fc20faa005c0330016015c03183ef152a3bfc1fd8d0319da2a240f38c9b0d1e180443f8cf71a1634b4546855d0fb6090467d8d0f1a4a22dc3fa855b0efe37346ec8db911e6153c6e08dd50fa61b1c145866f063619dc33e87fd1c8e3b4c5498e9906e20db470386891c22208c02185571c7e21041c187f306ce0e3c75086d71c76189c3d886f108d1010e0318a931d3200cc02b83ef152a0fec6968a8d0aba340c64d87db048233b467d8d0f1a4a22dc54481e70d1e180443f8cf70fea156c3bf828b0cde0c6c6e68dd90cee342c6dc88f30cfa370472383f907ce387402181588067018c01980568017391c69680570d1e018c54a8a93066a002c542806700ae00ca033cdb900ae0fbc546805b152a3a642ab855d1a06326c3ed824119da33ec6878d25116e2a240f3860110fe33dc3fa855b0efe0a2c337831b07f637346ec86771a1623cc33e854f1b8237543e986c70d06208c3fe850515260cd47698375149a083421e8435066e381c7088e2b1c7e21043f98eff071e3a8436b8e3b0c4e1ec430788bb1186103c3678799070a2512031ca9300c609cc137843880c702d47698a9500a62a2402b81e719361a3c300887f015e1ff42a78e99010a2a1477f8063015e2a5402980b51dfe2a3402b8ed30ffa3a640428a851a5a2a240f38c9b0d1e180443f8d030fb6090467e8d0f023622dc6768cf70fea156c3bf828b0cda0c6c6e68dd90cee153c6f7867d1c8e157454381ab0ce6103c6e18dd502aa3874033827b02ce1582033cdcd1baa2a1448685050a9e37bc74c8e4715223ab4544811f1a5a079c64d81ff04f6019c2b08b21195e14dc23b856f103a0182031ca870ce605546138d2d151a33b467b87f50ab636e46e08c11150a340c64d87db048233f4687811b116e1dfc145866d063637346ec86771bde19f47238ead1512090c031840f1d823b0c18f89ab1352143a0aac87710f229343f0887a810b34b454481e719361a3c300887f1a061f6c1208cfd1a1e046c45b8a8d19da33dc3fa855b0efe0a2c336831b1b9a376433b854f1bde19f47238a911d5a047c18881dd0a5e03345438db90d9e2084298808502d2370436189451baa103c3e987b10d8e384c71586891046055429886cf0a9e37346768cf7151a15746968d03061a19841d08619036200fc77f88df0809055639c8e070c4e390443588410dae3bfc192401b8036055205aca9500ae02d454441bb969e24920c7c25b07bd055600c801d037503c66f7867c815f2a4c0788d2d1512015c0f38c9b152a1a3c300887f1a061f6c1208cfd1a1e046c45b8a8d19da33dc3fa855b0efe0a2c336831b015e0fec6e68dd90cee342c1f78ed31c8e3a640aa8db90a9e37044798dd50cfa1f4c36382750aae21dc43c868304763bfc1b8836d104625147038e3f081e384442087b10fe6189c0c7427580ae02bc1fd8d031512079c64d8a950d1e180443f8ced19ee342c6968a8d0fb6090467e8d0f023622dc3fa855b0efe37346ec81551b7223cc6e0828b0cda0c6c33b867d1d320fbc1fc83e71c8e387402181599da606ac2078eff02b1010e19a8a91023e077437d87e50085055602b803380662a42078ca8d00ae2a5405783fb15260cd40058a8518220fbc02d85571d3234b454481e719361a3c300887f1a061f6c1208cfd1a1e046c45b8ced19ee1fd42ad877f051619b418d8dcd1bb219dc2ae8e47150e309c0d587330b82103c6578dc30ac214346ea83ed097a19f43638e130d0638ac4118e3f10821fcc078805707de016c2ab8e99151a15746768ed307f6373454481e71a06326c6dc854f0c5238ec36b8ea11dfe0e3a078ca910066) (q (ReplayFast.packedGroup 6 0x69c549844d120108261f183f3153d078e42f83608313135c54385490a8e11f45488a95098e2a1c0c4804303a612f454787570e8a1d443ae875f05aa200412c831d112a078c0f88a8d15261b0c19c81dd12de1ba454f803f0412283c4f686c513ea1644491849e89af2a142a08a86893f246c1b742d59522074c09584070762283c1808a8d15260ce44b787fd05aa27b443a849f029506262a3854904b6048450785fb09820e643ee81ef08fa062454644c79522094c36c44bd95222a5425e82fb150a150454344bd880e096412d831d08162a4a0c4c1d30eae1d74458818901fe2a4c1e687e68973206c2b740e190be03821eac3d51521121e54385310a3a164a23bca0f13c10ece0e18531076510560ef81d3082911be36b84631c7511a654a87d9099104a6220812888cb2a2407e817b02910db6494836c88c3147c18f8a8888af026c04b85c7150d10fe2d7861f0f1a1532177c1df0ed20712168c2d1198609043ed8c9b19322b74662415982b22a3a01ec03d0bb509f611f82ee84bf09f412f42df81260b7a1dcc09307710e164368a8c80bb0174542433d811e0e12043c08706790dd60438374885b0ce44a08a1108a104660858118822b0454543404380862a4220fc6511165107643c859a881f183c54a44058f1a1d22065c877019501ae0d7806a87f721cc38d43f984aa1eaa1f6c79d0de50fae43c84f0827721e409d4013801e004a1abc18b08c9097612e8e308033007400c816680bb16f41ab404b86d624c2014c05d0052012a1f3c6cf087a10821efca4f09e90db64d9836c834b23b448c81a487ab1a7c39043b5867214d21c2ca890a6627e41c2439585f20bc427c438f90360d7c40a80de84bb38cc0ec825c86f70dec54643858be616921c1ca1513010dee27f856486eb201411f88ac867b283c19e427584ea27920b7c14115aa05ba1b8c9410672283c3c7429585860a521b7c02b0d921afa1b6ccad15162a2464c85850f350d9e52785e684bf097c2ad43539c7a1b5a053c0a5014e051a19bc78d0e2909d65aa89e284d309d44378268864b077c0e985708613074c243412f8d9604ba08dccf71a22046a181c80108a5052e4fd89f902950bbe255841c84bf24a43208cb710fe33e4184825f151903b60768a88817f37343bf80be85d7217c42142df812a12844b1414982922a2216ac315061a13e20c9cdb90f61062e18187a282cf330c662819315121614545818b02cd0b063fe8a0f05590abe544836b069224b2156c7e1123e212a13dc3d505bd09e63338665105109d6015887104d109ce542890d094a15ba121c33108ad08b63fe846e828314c40a0420d8f1a10b2102c44b0cfd046608c88730e5907fe0f1878083e700ac38d41db912e226c01e41b18bf221b20c4c61f0a15061648684a5080105b609b83c082cf06140f9415d893a10520acc35306a217420aac33104f10506311869702d904a62228a9e822b1e3416040e789ba3b02072c31305dd02a642f80a8816b33b467b8605151902be3fb8a8c80b73484164405785e20e82029c3d7152500ce4c78b2d1315001e3fe80068017293430840078066283c00389fb00161c0c02b805307f6016c0948879127a08fc4f28a5d14be24fc1988b4f151a2a1c3648a4d0f1a147436188a30b5a257435f803f03ea25844bb846080a7283c005803300b6014c00389fb10f221dc11f8703127e02ba033c77b0f41014e0198a8d141e002c364800700a627ec3818a870f1a0aba02dc2eb0ffa283c0058007006627ec3818a951282016c22385e70d9e2a345078a870f1a0aba02dc00700b6283c01989fb00162a2402b8a9307ae0394507870302822a442a78db91d322a4c49f8ead1dfe37347698a8903ce340c64d87db04820a2c5468ced0aba1b2467d866f1a1e349433a867b150e309c05a878d041e08fc23e851b0c02019c361895d083a12ec52f8a5d10fe117c01d80e719ee13b43fa826705d20b2408f81d309fa381c3bd86eb003608142258dd902ba26d46f78945022903963818a8d01a611f405a40bf9bb2056205ac6c9150e1e3405a40858e8e1d0c4f040338ffa00cc13786d880672a3454a8a0f00161b240198a850ed214140aa855d0a9e3734544805703ce326c494860110fe340c3ed824119fa343c08d828b0cda02fc6dc86750cf6391c00380851dfe3b4c6768cf70fea0b243bd8dd901ca059a0b4ca85094216ec2e94167950a1da44868e99150e06ac2a0871f0daa181c22f860b02b103960698a0f01c9056670e82ac82ab2a4c75688b9066a062205fc0bf150d03965a78155150a14144868a93141e0cd43ba88dd06f5034e54285450fdd02fe0198a0f0016001c5468a850a82243450781cb0fde209440e8703006a0f1a057c87910ee0cc4543878d0ff500d623e897312ee08a2019c057015e0fec5448a95151a02fc507800b000e02145498335087e0f9c1fc89690862039421a8e071dfe23741ca8e990a9e373454481e71936309c107860110fe340c3ed824119fa343c08d8ced19ee1fd41648db90ef637646f786b71c8e2a1c548828b0cda0c6c33d844b0ffa1e34364855d1da6283c36180331c3a38a434488231c8e33b464d8a89141e047c0e980351c7e21043f9838f1d421b5c71d8e251c221f4c6ea8dc10c16181c18f822d182617540888660817f02bc54a8a93066a) (ReplayFast.packedGroup 6 0x3ae07587868abf342c02d420f841e21fc35588af0f69156e2368cb70d56021464d87b4859b125c36d8c9b0b0a0b3464c4477893612b4336845708ed081e23682068a4b37c435b45239be21b1a284cdf10cf913d66f786c6802f1dfc00b44e78efe376a265c77b002d0b461688cfa85170b441454241848233ea256c24119f9126e120828a88c31184303449788c233e2249c9290c0112364948640841f083c3004391812e0e4212ec6d104b911ee4428a9486bb1f5c1ae43bb87960eea142c28515210ee61a084f486eb1134284436b81220ee218fc515063d06860d08a848197297c1b540899006032a043c089010d0cf60458374811b023419e441f8ffe107a20ec6cd08390e461c885f90d0111de45b8270821f2024087446d841e1902087c4bb021d115e681855d0bd110ee3928500865f09341974325942e146a191c90d09360c9218cc31906450cbe17d824900720cba0b7ca8b0a62188c0b741459522091c0a244018b4e2a421ddc9fb079a2354200426b88da09ac764433b92820cea1b6c63315150c864dc8a94817b02f4425431f8a061c94474853a81bf2a1425280de85d71b243c686c2859b079c54542c7921a0baa128c6cf128d08b612583c0835713b41764175951605dc21d817483431c4425640b58c421aa204ec43d0b6902165458cad0b0a183a03dca91031616aa030c36d0c0d014624b882a808b2a542108941067211da00bc6770cf2204c6ec400f951a309c1078493016a251415981ab0ab6326c544801718260c842918cad008a003c1fc8a90801f0114007831d002a01440748a9080a30ff4022c7fd184e083c24980b5128a28540d58c9b1512156c159801718260c7c22b8c3d150e1e44022857d0afe1be41af8810808b309c1078493056606e40e081af034e2a4404e87fd016a251450a8a8719362a242ad81ab002e304c18f8c3d1876173422b87910d9e01140288a91097e115c17484ed00c2164c1cc885906be1f8c1638731149e1a22028ca8f010a13b42c183570baa1be404c807b00a213f2042c7fd142a12fc22b86530f220e64408835f09de185439886a907be04342738973010901464fd8050802f2a1c3c886cf0a821da409a81d31522069c0e08a5d14be12fc07c8a150ffa1ea40d087d1142a1da4282890d05be005c223864c83432a3c17484ed00c21cec166852510b20d7c1d7855f07760684398409d984e083c24980b5128a0acc64d82511512309c1078493016a06ac4a28c9b05662a1c548861b05c613b404e8a87097e2a4430d82b30f221b3c2a087690e76149416685670abe158c09a89970cbe1c844e28a5d14be12344408a8f146608b204ecc13063e194c61d845715220b8c5448123142a12fc3c887fd0b860d7c30a86a903060b9404c809d0dd62a4a128ccad0a460c8423d8c130ca61a3c1598a870a821e4400781af0d2e0acc54381af0a82331434787910d0e003c28b82510c3a1e4450a86dd09961e9234bc61d0b25094612883fc8d1f12fc5434687950e1b3c39286e10a221a1c0d3871c8d130afc395466b99da046a2d2c7fd0fc2032c2d2466787d6090a328c7dd109519363cb8621149e1424113851708f918ce50c887c8c3b13b430845b79252148a057c51d123e16da00bc5e5002e10f442c87c7015e03fc01e40178bca10f4440400f801e005c18e461b84b2096c18e4617952203a41d8456d8ffa1e9a2adc55b02d602d44a2820f184d156e2ad80b50926083c613455b8c2e1ff42ad83391525156e3298a870f2228442ad8011001a250454489e713f61fe40dc8621097e15b43548183028e00bc0d546178566124c347455b863a0cfc54942b39a5a0acc2ad46138fba182a308ca910d3e0b8a307ccb710fd182e54388a3116a07ba272ca910f860bfc20342c985660b2205aca8d19da02d40d384e48c0b069c3c24603894a211a2f9ca95088e0cd4206456f8a5215ba2f4cd0f1a49176e6e6854f118115be2b786028adb28542b645d38c2e282c35986a880c71f5c03145d1812217422bdc5050af5174604986bc8a9712c42a5419b84a6066a2e4ca1111cd16f63fe86c486770cec54a41e3896a078a2a5c7690a9516ce4e989d7080902f605e885481eb1e3428e80f487871e341e145a5949a0fac43d45698c42142a280c5010ad115d648189e286d7291c3ca8a0d0d7500de54483d715121abc1a4836b006e1baa1bec90d06f915b641f8a8a8a9713fc31943598aea2a5211ac43506b1007e00f82350ada059a215c435089a10aa201c21f0a95047610c811c83370c4c0cd43f18fba0fc4201459b879601941e045698b7223a42b4459786260bb214ac1ef0f4a107a038ca8f00e20a522b7c8130fa515862ae80828a9313b42ea4359888e0d6206dc71b01b61c4a2a3ca4f120109ce542870d0eee14145908272866f0cdc4f887148a8b140c29d40cb927a032a29ac5150a3f23a4470451b8d8600fc13281e08a1b29343f089868a172a2c0ba8abd02ed11ce324863f025a236c54543fb941e12ac4f342b3834e2a34676847284bb186c3c5878707f50356544811f01a9000e12b800304b9089611282bf0565071e298878b038d142652786210e2913d60d685b289e31d041af44e59a0615744ad44dd952a0c7420544d7886a2a5225ec24b02d9127e54a831d08d10b5654882e505f622aa0c4ca950312))) (q (ReplayFast.packedGroup 6 0x4d428d845f02d600c6374800f037202dc05f80311d5902e63fe85f1114227bc42e85d706e5018e3fe8039152a27dc0068a0f0d9202e452f8a5d166e1d4c29b8a8709da0f6c2e88361109612a428b87d700c60ea41bb8a4312e60fec0c8870481732a5401c800d017203b65078537150e13b43c684051096196c30940d59c3a384431881968073381c5478a89152a283c3648eff1da62a14609811f03a61ff401c8db915263a64723809501aa1d4c6768e1d1b9a340c2ae8c9b0fb6124c25684570a9e2a1c24d866f0cea19ec225867f104633dc0298d0b1b82016c6ea855b0fa638a470886310a2503565478a851512047c0e98a950ffa00e454980951c8e3a646dc8c131c0e283c3648eff1da62a1c3c68ced1b9a340c2ae8c9b0fb6126c3378493095a115c33a854f0cf6112c70e867f104633dc0298d0b1b82016c6ea855b0fa638a470886311c4a0fa204ac01b1512076416789b50b521a94232885f0dd627ec29040539a06326c2498cf71a162a240f3855d001e09dc37486a7184e146c01f822f012a171a01cca91152a2a14544811f0072014c07680d503022a4c0ee8129952a1ea429b830d025224020d4cec301ce117c42f80e1078e246c4b3896b03e5044e544811f03a6044a0cdc7670126027c0d841479b9a222c0a3407d80fa0b0c15a410b90a2263c4c2810b071d05ce329847e82cb370c6ea87ea82c7153c4ab40918122024c43341478a9e1e4a053c6a7014d04866dc87270a52148a08ec2e70dad04665478e0908c624d2089ca8f060a00e41eb850d00360aba05bc4ad0cd60b22053c083032501b64208eff0921016622a8544808f297c441403d87de0d0c016c1230459004e16387c10f9100364fb8013000a1da422387fd121a02dc364800d005a07040dc8a93006324342238505066a10342bd843d0b3a220407f87c71296059401e402d92022a4a006ca91000a111c00984c1001a00c40e081af0f86270c016834702322a4a018c005088e2404549402d8f8611d40168a89094e00c43844041810615ba009ca93151e00142238470801b011c009400593ee2a54303800d00da1b243b487fd141e243405b8a8709762c4417581130c0e003454384bb121a02dc03682eb15261b2450785a5152217343fe83130c121a1c36c85ab12021ba41368445007e0ea402c8837000a1f1c3778a8913f6047408f858d03ba029c17a804082271b1404f83770832145c1c2847d03de044c190411d8b7e16042c4836f14be28342d040e586961a7c090406d952a069c4a18a92801b003454a40499d823b0c08e845e80671304311869902e500365478a93001a10a4549800d0672181c0cd86c9150e12d41758b111522293c01f83a90fae283c2d985bd00660fd40248163077500360cd8d030aba2a1c25f8caf051619bc25a8a9305d6117c5888a8f086a3a6454886c91d5a181c7698a0f0ffa0034211870313f2326c0b587db095a115c723806d0cc622440d4406d9b7219d477f84c90c12003c16486c5002e1a5c05f400d9526066c30387fd141e2a1c17584b5097e12ec54886c9151e13045278445088200fc28d83a90cc22124006807b000a0e4c23e887b1512089c381811f0c4627ec1dc848b0906129c0a38349072a1a9414b80e500da03a20a3c177036e051a1fcc4af0afd066e5478a93086a069c212411d935226ac247404983362a42006c1f9023a04c421a83130a8613dc3b4869b151200341a083b9009210821c9c8350c05003618981f903d6003407483f910762a1427b84a7072615c2122cead10ce172c122405180a224da357cced0d4d012e65b804a8d371294483807b0ae1013602683ac8d2f293401f468f8eb21d5413a46898136123a343c2470db10a263f08a0f131e042c14441a98492093418e8a0f0d921ba40ad81a907510ed612983b483772a3c486822103761b02080ca0f020119f63e985228cf3242442d882a8cef2a3c182806f052110be445842e8c9b37042ad45a7941e169a00fc6db003e125a320c13b048505163c9855b111637046e681451b71181e3c68a86823b0cfc08e45cd94ba109a2bdc447066a17922adc4e70c0d0c863ee80328233111c11583208173283c40740b7817202dc08c4525952a111c1a185e48a1b2a3c10f843505310a46547821f086a0a421dec941024a0ef44f040d782c2035c0fa44cd8ab632b45458c27150a30442e085550b9910be3c987af0a490f96220842f0bd5094622b8cef023504663b4857a80a321844de80510d922a32028ca9310c225041288a8f142218842868a4d0f1601442668a9280a31ff41f2811901b611f403d805084a32a5421a825112ca1bdc54346338f160dd22a5c69f0bfd123e2a58a848317062c17b848e8bef14c43c681c282df1c64406816f0e2d173636d8cc519862a1c61385f70b9908b61e8822c85cf3874173461b81e2180428440858926021464d455b995a156a303c7930a4a18064098dd487eb094c1fa816c8bd32a5422689fe8b9b1b6c3b984968b6b0ce41e045a789562262028c35f00a213f22c9c941066a168a249c49310fe1aac45785b68aff15fc54645858d4e32bc3da457f8aba23c22beca93049a09240d44223950e309c2e08554809721fc14d820e803b0c4c00e82230095159e353829b08c10896223822483c313bc0f041db875e076a2b1c5b70d4d) (q (ReplayFast.packedGroup 6 0x2a44021896f082e1b2409b8a89079a07743fe803b152a04dc20b8a89079a1ff454881dd12de06b40d7861d0d3e18442da8315141e001c27c81e30292146c1ad8a4f0bc900ee4808a4f088a0bac507803f04ca13e418780a5078e06640a4854904b2096c3ee803b014203ec0f581f9087e09f2009c013008e09cc5434047952a003454984c715222a143b486c9151e17cc2068359000a293c0d681af0d3e2a1c2fd8a0f05aa10243c6816907521f5c1cc4013801a2a4c54481891522131c07e8013150e276c3a98a850a0a2a5400681890ed21b240238a85152a096412d831d141e24340b480de808f17fc4e185fb139a001452f8a5d0b1a01744aa836109d616fc05f88a0802700345428a87080a277c543800d15262a241e68a91098e2a14202801307de0bac0028a0f0f1a14140c487690d920edc4e185fb0cb227242c6805d12aa0d8402380ed098616fc07580b880271e3454285050ed21b240068a95026e16d425e880104b2096c32c89cf063a004c06f40fd952a2a4c2638a91150a1da43648a8f081a0d643fe8a4f035a06bc507869f150e10243c681690a35037e374851a817f178c43283df0751019e6dc8dcd0a9e019a05bc269105d029654882e3141e198204ccdc10bb501ae165862a8073290c40b4031995e017a00dcced07f1003600d8649152a00340188a91065601ec18982e3100227e413a87530e722a3c54985e90d1e18244808a4f007e2a1c17584a2801b00c400d86490ece2a545428a910c120c4c343800d076201ec19e88010c0627e42528275105620a43af86f50e1a037c2b88a8f03ea13dc01c83770bf211f40f786810266041c08b8a931312018e52789008037006c54a844d13fe2a4a02dca850a82025c34440499c3a018a01cca9515220c4c22382310c1216ac13f846880372a4c544811f00622a1c175878d19361f6c24d855d1a0619bc3648eff152a3b4c70e8a911c8e1824189868712021ba42ea83b11b72111c2208445007e093c12a803903a6077417482f5039a006c6138e0709f233b40ff820f0dd6090408d8cf707a6029404c86751a1611940a48c131876016c4da80fb1d320124265861704ee112c0358dc10cfe139c411824480732a1c175878d0d922a5454880310c121ba401f88671202111c75686871b7201ec1898e4719361f6c24d855d1a0619bc77f8ed31c3a2a143b48541092605a4256845f0752115c33a80bf1a16016c265803919361f6c24d855d1a0619bc0188a9515221a1c6dc8493095a115c33a80bf1a16016c26586c9150e1e3430486e9150a150403d876902d20ea4175845f001a00fc48084471d5a0c4c1d88255100217547238eff1da638742c681cb01ba129c74c80b7152a240422284410dd22a2408f8435072a0a3435086eb0d1a15340db86230ad102de703844b0cfe208c1e787f3108238fc714864d04ee02dc50782650fae32bc42b85830c6500e65478e0908c610d4225883d0cfe00e465780b704ee05147148e3f10820ca41e78a8f08c6382470e864d1c5238fc42087f31d3102fe64d849319da33da05bcc9b0b6e2a240f386ae80c718c401b8e2880a73874342867f1c52118c703864c809308bc2b340399422213a01bc4f50c02148a009c90d00262552018c031152a11344ff8a92806b15840c94031952600c43248a0f0d9200dc3fe89f907121e3c3a98423149e00fc543860d04ca00d41e34037952200c43248a0f151e00dc54a80310c86283c01c800d0a6e2a1c276878d021e182c403865080732a5450786c9150a2a1c175878d0f5214dc37484ed007e16f201bc7fd13f20e243af870d03362a1c17584a30cc2099a018ca9300a6382401c8a910062118c681855d19361f6c24d866f1b9a3bfc7698e1d0be63ab401b8db90a9e3a647238a87184e1e342e08541041e12b422b80630cea304433d84970896342c33f805b1046249c3c98e291c7e21043f983cf00921c7c1ab85d0806f2a5421a8a89023e100c01b81b912020a7424a4053952600e42828769152a00c4681855d19361f6c24d866f141e1b246e68eff1da617cc75687fd00a636e42a7890d1d3233b412084570cea19ec5438c2705d61e3416f820f1c8e146c22f86e9001e02dc05f40d586be24cc0fa4053952a00c401c8a91001a27dc17b86c9150e1e342ea866309da092412685d106ba0c7437483a880732a4c6768dcd1a06157464d87db093619bc6098493095a115c54a8a91006200e46dc86750a9e19ec74c85f3150a1ff42318a0f0d923bfc7698e1d19ee342c02d892701e219fc54382eb0f1a014c6e08dd50fa613d47148e3f0aa6391c39c8841015207ea031ce09152a1ff454481d305f6047c2318c9b0fb6283c6e68eff1da638742f984350226006c109869d1d5a36e42a7872f074e1ae433a8e990cf603f40a5844b0e0619fc293800f016e37040a38dd51c521f4c06a4039950a2a240e9811f12b20cbc33140319a06157464d87db093619bc5448a95141e1b246e68eff1da62a3c01c87690a0a018c6dc854f0ffa24342e68a931d32047c0068ced026a090452f87530ebe115c72386750cf62a1c61386e105be06a410780310a3504d67238a89023e018c74c8a9300722a3c7698a871b9a153c681855d19361f6c24d866f1b7233b412084570cea19ec54a890d0ffa14143b48a0f0d923bfc175878d05be) (ReplayFast.packedGroup 6 0x1e243ce8b1b042a012c096864b00b1012e3c788a90a06012a037c2b107920782034c2e113f2283c1c587dd078e13bc1af82b104262224334838080b304245078a4f088e146c3c4879d1636213410a81df00b211f427d804b115101663ce878913f2042450780bd02b603dc06385f105c2199451c8a330435012e1708075147228cc0ed40298052102c0d681af07a900a6052826d152233b412084570aba340c09d8d2d116e0c6c0cc8c2705d20c5418687211002391c76985f31d5a10d45078dcd0c86009454389f90a9e3a6402c834106e210b4096864b195e1bec0258cf7104e222c07880291b7201a436786cd0bea090c0eb83a1036101a6054854f0be63ab46e680690a9e0c5418684ed03be075c10983a10cc206c42888a4d06621f8428f4069909a146c3618a4d08be06c202cca91014a1c8440082e9015221d42a7826d19da090422b855d1a0604ec69688b70636066461382fb1c8e17cc7568dcd150e10344a38a4f01d61b3c3d4851b1b721e5c3ce8b1b124e32bc10a80f10096198415982e1036228e4519889f01ce0162014c2e90f521394264806f054e16ba012c0a5151e009406f80690e4200a423340df951e16c454980a5004a0d044a089f9067202f409686fb141e1ff42288caf0a9e3b4c19a8ead151e10d46e6826d0aba340c09d84631c122a1c6968a911c8e0ba417d80df061a0c546138ced1b72012c12086d3023633dc33d88b7104e08b422580990d06384437e82191c8e21041948e091c222a443fe8341151e27e4507894106720ba4054887509da037c17d8ed3086a0cd423186cf02aa207c7128e1d149a14743cc82ad08860a7c0ad83a906be21742c387b901de067a10cc4c90bea03ac0eb83a104b1067e039853a804b2a4c5478025034e10aa012ca8f0b6200920bbc1f90a2e04c419b40758a221c94361819f0a7625dc2c54025941e2a4c5488a8f0e720c5418684ed0e4220041f28a8706b2103421a86cf035e293c14e87f103c621d410c851b063a04c42988797163621340138717004a188c0a0807502ed09f661381ea84ef19a445e426d88da309a134c2070925099e22382330bcd09967698634845b02946968067028e08b441342599d3206c2122c20f184d08ce19a8a928463186410a86cf066d08be30f8714837b10d42cc41a380562032089c52b022503be526851d123e078c1d48215037a293428e891f03c60ea410a87890f3a1b141fb80ef03460ac20dec7890f3a1b14240827507ee03bc14c8779056208842ef81bd04f107ce1ef85e082131ff40844113822607ca116ca910afa0d52106ce25041905b61f1816c8363222c6e080531baa208c3e98691009206c2109c72306d107362a784f48353049c40f81a883830b5c16c8a9e8373210440f868b13fa1a440e041a993fa06e20aace9902a9000e0e68ec11d860e940a488231c4a052c42089390d2a07340938ec304c226ac08380030351083674c81490c4a208c1a981548417384436f8106840f0a6c30741fb820e172c39b41b7824e06da0f9c107062d07360a48e251046052c0e640919c4a02442b941eb841e0a6c07041cd8d22210426741559d420552036c7b3104601b20e0c12703733b2c0dbc1b7062d06c6093884103620c5a0dbc635020d06c63cf810682ab3a645498155071a18d40838317086e05ae34a816b072e3ab20d4c81f0c6a3a841c6419b9d4205520cccdcd0a9e19ea0cbc4591c7a08ca0c8ce3b08b906263ea869283031f5475d416b8fe61a4a0aac7f31d75052e7158e40829338a434241459c52390209dc49b0cdd04d6145866e8267126c33641279dfe18da089ceff0c75041e77f8638815b02b416887db196e16dc3558cf70aa222dc49387931c5238fc42087f31d72342c4788dc11baa1f4c7088e251c761b5c7508eb51d9a14ac2ee828b0cda19d4265844b0cfe208c34a84370c8a082c79440e5869a039207ec09f0721007e107801e804715ec54a401d8046007207dc4cd150d03d609383b881db10bc0a340cb8926125a052c0a5152900ee19983ef0075029654985e9014902f6507878e816f02f4055c15b03e9029600680a5150e03b4364851d0f1a1afc34b8a4d0016032c09d840101121904481823f114625741d483510b6201ec3e38159119203d41068a5d015602da07ac6e30dca134a076ca4d0d92002c3c6813b010e247c50787e1095611f41988155017a061c1d440c78ffa031c0fa40eb85521752063c35f0ed9029605285b1151d02960528a8f152600343fe8a0f150e017406386a31511031e5078649018e0e2202ec91f03c61b24526805c814b02942d88a8e814b03ac351800d0ffa2a4454782fb0baa13b43cc885d14be29740528a8681d72a244fc8b3715222a4c547843505f600341b885e505521752070c20710fd02666dc809881bf19dc27240bf81c21e9a05cc91f073102be526869709e1029652686c90f1a147417580f509c60dba050c4b50b7602ba009cd030aba157a006c00d00262a5419c8a9280bb1e3428d4047863a08d201dc3cb0979004e54985e9152600340098a91008e2a4c0098a870f1a003420b865f0d9200ec0cd805d001a2a4c009803b03362a1c54a865f152206b40d7869f05ca27e418382eb0ffa128a02ec901149e09943fe8a0f0eda146a023ca8f0e42096412d84dc80772a1c3c6800d152a)))) (q (q (ReplayFast.packedGroup 6 0x2a3452686c9151e2a4c21a8a85152215043c6840503fa047c2d684c90c4601ec2d58469107a03d438f800507520b6c181845301d207e411f844508821ca41ca88c9090e142a07dc62708dd03de23186fc81df118c34140ed950a2a1c2e08c27182233dc0f580fa81cb210434183290d2206a206fc1ef0956061a06acc11184e02b42b340b78512168c25580b6815338440248e2500873ab474c8a93108224e434a80a90085008604480210ccd0336252875a818f094c229406b873a01aa010c0210015000e7568e991526391c00182390db2095434640bf90060df205ec84102a902ee1208132816b088403988a5052501e66088a85150e309c03c40ad9822088c54240ab9d322a4c5478e0701da38440a48e251046052c42081551272207c34a80a99c6238cc0ec8127120a07ec18b40a582ca384204dc2cb017502564fc8184810b080435340798b820a3a03aca871516285421983fe80e337340b1406f9522092c331406d9516188450c84bf0f2e01e2034c54308f9013e246808480530b4422b4027923e02fa000ca950ffa000454486a300022a2454380a5023e074c013804f152214bc30486cf035e01a40bd817f136a003c6e68d2d04da326c613820f095a115c45b888b013207342a78db90aba340c67681e7019a055c65787b50d4e020c0818e130dfa04cc36984cb01e21a0c72388410652054c0728ed3109a1b0c5078155103e389470e802913260ab2034ca9315121bac017882c809f02940008a89023e0c42025ca0f097e08ec3cb80b4804f1ff401380a500022a2408f86090a5d009e0138a9280871a0c40f88231d421a5475a8ecd036d009e7238a9100022a24052811f0a5e003c0218db91a5a09b464d8c27041e12b40e9860508ae22dc6e68927013207346e08ced0d9e0c240f88a87109a1bec2a78477099603c401381e712de02540ee804b0d063b4c507804f086a381c70886fd00da210440f832902a9013e3618e471522153c6e685e50046293c756803f00b2198403485d51c0e0bd41d0806e808702940008a89023e0c42013ca8f004e2004390402780862a3c2318e09014a09b40008c9b1512309c10784ad023e079c5438d2d1522391c18885b10e421a8c066852f05f636e46e6818f0e7233b423b84570a621b3c0d7800f0836013c0388dc10a9e01a476980a9116e1b0c00b81471116009c30d8a0f08be0c3c341851b00de00a420c8ead089e25fc11287c50d4a0dfa021ca8f0b62010a037cdd50fa6384437e806d0371010e03780a500022a240e98605151e17d4543811f109a01a40f1804280df2a3c2068a9280db157468186271c4a040c70e808303fa1612034c4ed05d101660f183250d89010e3678a4f141e146a000c0a5000227e40d3839b067611cc05e402592723b2c31a8683103e208c75081891d6a0a02000ca930002105c01240298a3a293411840259da600040148a0f014a09b42ae8d03027600945438d2d1522391c2d883fd04ce0cac48086e91c0e20041278ead0bea33b42d5807b1b720424222844103be074c0eb81d104820bd44fc86d31932115c54f83a11d32124c45b818d19ee132c413844b0c9a016430c8177008619741c540599b72124c67b88271b82157468180dd09fa1a0c04d88d7104632bc34885b7024e1a9c18b80410415010e4fc853302ba20c2014c1ad035e02ca000c0a5000233b419c81370052381c5078dcd0aba340c0128a871a5a2a44723865f1b7204243fe80430df625bc4fc854f0096099c21085fd03861ba42fa85f71d5a10c464c8c2703e207fc28d8209041e0efc0c686cd19ee0f04413825b01323844034838b011224f43e0865d0f9a38740ad81850c3232bc7128c1301ba171c02f881f1d463a6402c4069841e33dc41380991c22153c4fc81091b72283c6e686430aba340c299883109c2021c24e84bb182638743a7841501aa389442c80dd0b8e3a6446b881f195e3a8402cc26b0159012e5488043067204dc0d681af0d3e1844172831506021f2a000c0a5000217d40e98c9903a2075c01282671d5a1ba448080291c0e09b4676824108ae1574681813b1a5a22dc18d819908961ff47238ed3150e27e40258a9119da391c76982ff0a6e04a40758c27053a0e7470e820f1c6233dc74c867f045a01b2025c10900ce012c3668e9900d224f423e8533010e12740878e1d0e9e1054609814910b203742e3827d10461ecc67b805880d31b340848db913f23b4c50786430aba340c05e845102b6192c2998caf0486309c1c587c10cba1ed470e820f030a186467b8c1301ba171c41385670f66026404188411c221ec410640599082209c0aa809905b900060148e07014a09b4676824108ae1574681813b1a5a22dc18d819908961ff47238ed3141e37340128a870d9e06bc3d48db9021227e42a78e9900022504119833f06e210b47568131195e01644fc8a0f07161f743e08069110e0f1c1c0827904ed0166299851700b20b8439286c3147228cc3c4879d109a0ebc0ef874f0cca17c202cc45f00b229340d882b3040e091202cc21501550006367804b13f20424507864300b200042f5843d05c201bc27d81ef093a12ec3a780d510b6217410983251492290c1b1405993f204240d786cf141e190c18e813103ee01642f5843d05c201bc27d847d03de01a405e404b93f204245078a4f0a36) (q (ReplayFast.packedGroup 6 0x1d2c08589ea807f2a4c5468013001a2a14545841f1202250c527844700d2102c0068a8b0c421b243c580db007e1ff40068a85151e2a2c20f806914320dcc545878b0c42194c4e084f280d31da449b806902e5026e67684ae8027004c5468a891526026c2058a8f04e62a1a04dc01315122a4c3fe89f90136004c5448a8d04e62a1a04dca8f128e2504472407d8842234c461809c802701f40018a85151a2a4c00987e10672283c3fe840b151e2a1c13982ad12fa0f1c2608089951e10842f4843d0a8e06ec28e84ef000e05bc044837880fb2a340018a9300260ce43fe807d142a026c1ac8a8f0bd224044538621149e1c54542890d150e235c28b87d108fa213c4a687dd06f20ea402c85910e3d01ae756811d1d420e3475a81131d8e01ac316409b8672103a03eca851526004c095800306722a2c03e8ead06b2381c6e6854f1a5a36e4608848d19da02ec369867b089638741208caf04d2046c45b80670292249c67b892f03ce2a3c2108431151a3a645438c27015a17041398c9b0bd2240400d83191a0611146e08099032615740248e110aa61d947128939032e1a54750838d1d6a044c763862d073a026a03ec339081d004e00980030ffa2a4c5468a851202293c2238a0f0fc202a45498901149e17a40098089151a2a1421380030fc2283c3fe8a870e66021c05c891f0a3a0fb403e83790b2a1eda054ca8f086a251c41e83bd13d60a2417783b3150e264c1e3815b096213fc40a84b880271ff45498a0f015210d4231883d1132326c6768e1d000637342a78d2d1b722a3454985e90aba30442468d0302761b4c33d82410926094467b8013124e209c6e0861b0cfe3a6404c80490aa63b4c5428a87184e1704230808303261d940aa8e47023902a60018dcd0a9e34b46dc8a8d152617a42ae8c11091a340c09d86d30cf6381c2258a8f1202111c7568e1d1da62a145438c270b8209cc64d8493019612b412888270026026472380aa811b387423181e480a32a24252808d13f202fc0f740039526250c0014021886a1cd40d984c88007131c0018051018d000e0018a8d01520144542807d01a60084543407d951a1c345448a8b150a2a1c526851d023e107428285f50bee0c8c03e40c7951a07f454340a9950a02a42a08a86815301440018a8d018e2a1439a8531150e14f429f851d0151031e5448273150d02a6526807d845e090a028ced300062a3454280510e1a2a2402b807d1526240422380031da62a34028870d1512015c52788a706ea28443108a85150e1f4428b847d11fa1974079407d8ed205ca02bca8d15160034012405590460132028c003151a2a1402880d3001a150c23e8937151501465468051152624042238a4f1da62a3439a8531004a0dd40678a11150a2a1c29f847d11fa1f341c54051951209cc543404d9c3a02a2012cd03091a2a342ae813b1b7234b43698a931202111c70e8e471d322a145458caf03ce09a454380ad095a094467685c104e61b6c45b80d51936209c265808300f237043938e1309ce186c01b80491c4a014c2a9804280072a440018313018d00762f48a928007000c54489f9151e2a4c4a389410ffa283c4f5400395220134547800308c638740288d2d1da638246dc8c11091a2a145498e99086a08d47568a11107a15dc092863f1936124c25681330da60154226807d003a073c5438c2702ce170406584670aa232b439a846b116e097c0f681d519da132c6e0864d0632112c3d987271c2238941938e470b56015c0124055809a01445478a93086a000c11a883d142215dc31f8c9b024a3ab474c831308c638747698a8d114e188437489850e2a1f8c22782bb056e111415e82c3057e059c7048d2d1b7230442468493095a04cc3698251116e132c225867f151a15746818a85038a01540ea8ced074233dc4138dc10c9a1ecc2a98691024e098408386351d9624e41938e251c221bb404186a7125501365488a8f0006118c70e8e0900a234b46dc8c11091a2a2c6578269095a04cc36981e7023e02b436d8551116e132c225867f152610d441e8a85150e17046138e991da62a342f48d03104e0bbc2ae8dc10c9a013467687b30ace154c04187271c22389419381550322189403c8c9b0c86169a001c0031521040e0fa84ff075903d6301850e800701445478a93086a2a3454289471282000c54985e9151a03d40288d2d1b72340c608848d151a157409d86d3151e2a4c21a84691d5a3a647698e09150a04e402a81c3150e309c0f885c103fa07ac65784ad04a202b445b82cd0996209c2258dc10c9a03bc72385ab10460bc417c83a10d22049c13081070c6a3b2c49c884101ee3844376808319da035207aca8b03fa2a1a001c579151617d40ef8a87009a040c39a81e9151e38246968db9182212345498947128215e45458caf04d212b409986d304a222dc265844b184e2a1454385c1015a0b34413864d1b8215746818ed303ce33b435380830e4e384454780ef1d3203dc2a98469150e07f4657855d1a0601ec54989011c1236e47238003108201cc0aa85c501ea03ea081ca89011a27e42ba404d928e0d04542807b03f213dc0de80e9009903d664d807880a32a345428051001a2a2c3298769126e24fc49e87c908fd0146547805101ea2a244fc86490ffa09d2028ca8b1526251c4a0833500a103d654985e9150e) (ReplayFast.packedGroup 6 0x2a1c2e080d48087079c2b140219c3a046200ec0cb1a15000e0018a948037038436d8d2d0afe097c64c81e70135004e27f85b90f05000e549801d151a006c0018a850d92251c0098a8e800700740218a930036000c5468941166e00844a181948043250c010404395260074546801b1516010c0068a85128e2a3c06980ae8027004c21040439526006c546801d1516250419a800d0c322662020c6c90e4618641e1401d95220072019c62114321aa200ec01d0036000c5468b3713b627340198a8700b6009c006836c8067131c00ec01d12862a4a00ec01b00062cdc546801d151227e45498033151e0dc44a34021801a14e40104033950a2a242528769121a034c242805080431b240068901149e111c012401d80362a343648003150a1da43a9875f152600744a08947151e141448680d30b1a2554010804306ce1d02010c941001a24042108a8b02be0dd4068847c803b006c54980030ebe1d4c54686c9166e2a143b48021128e10d419a83410992293c012800d000a010403d8a85166e1b243a98025000a0cf4006875f0ed20b6c181845301d207e400e800d0ea6297c52e8a870d92002c28e81a503de0dbc3de86ee803b007454340219526000c00d875f0ea62a345428769151e1414486858d12aa008421e801b151a034c5428901084211a452780330b26199a021ca8f06a207d4054842080830cd43fe8371141e1f840854025804a2a2a019c01b151a1b240018b371da6003402b8025942202c2010c6c900421e1c0fa80d900c61c62010ca8f121a14140b0894b169e053c480800d129a2a2a00ec1690751006e00e8a9300362a34544840b151e09cc543401b950e007400189dd06da00745488a930816381c6dc8c11091a2a1c5468a8f04e6326c24984ad0266309c54285c10196154433a8d2d116e132c225892b02563a6419c800313ba19cc4ed83b503ce24bc6e68067124e006c48f82c10f321304044401b8816381c19c8e471b7238744a18901081e108400d81491a0611147568ced0862370404c88230aba159c02480831082064c49c86250d2a01aa00ec02115122a345438273150a2a3c4fc87fd003a2a4c21a8947120211a44a08371149e04b414483b3096a007c48a80ea803f2a1425287770c06040a00ece47152200845448a8d150e09cc7048d2d1b7230442468c99092612b409986d3150a24ac613801f0aa222dc265844b151e3b4c70e801d08c6209c33f864d0f662104194809d013223ac0aa4021804a2a14026802500823ab46968db9182212346138a85150e17040f584ad02661b4c08f892f03ce2a4c7238a910a9e3b4c546855d0e6629346578069015a154445b84cb008610d403e8021099220f439a83b31a06209c0408999051233b425a86a71b82095c04184e70e4e04840788a91086a079c7238a85150e170461387fd0a9e36e460880eb08820a94154891505e20e540558439074200cc64d826f00f2373470986290089010e6968db9182212346138a85150e17040f584ad02661b4c2658733195e2a342ae8ed3151e381c2ab827308963a6464d8ced1286097c18c8d031b82193439380790d06384431388230dfa010a026c733151501065498335081d00960128a87151612fc54287d1141e000c546836d114e18844e88a9312020dd41f085170fba136a012c11f11b62a14543811f016a283c7238ed3151a2a4c48086e900aa02d408f8d2d151a30442468c27150a2a1c2e081eb095a115c45b8db902661b4c2658a930dd2240450787fd1da614fc29e85f705de11f467680ed104e3704273861b004a118c05c8621129a235c1ba87dd0b2207bc1bc823b00b222c438d822700f61b9c25083ac804b2a3469680ed104e36e40298e471d32208c6e084e70aba340c05a8a0f150a2a1c2e08c271da630445478e0704e600943268c9b109e0104026405580aa118c21a80b9107a17dc17787d10c420dd44a685170fba07bc1bc804b047622c438d8227018a1b9c250834e80ab3a646968db9182212346138a85150e17040f584ad02661b4c22b88b7099615746818a8f1c0e09cc2258c9b19da032c23088270106370432680530e4e139c02a40b9951a34b467680ed104e30442468c27150a2a1c2e081eb095a115c45b8db902661b4c2658dc109ce186c0298e471d32208c2ae8d031c3a32bc01280d51c12020c32687270f6623ac05e404188c2010205ac44712022a4a055ca85107202d42e2409d95122a145468a93086a01ec3fe88390db201ec4808255150e171403980b505461a3203ec2f903aa09ea022c0f701c900fe28a87251019004e21e811080071ff403e8013007e2a4c546800312860652001c03f00061f8403e8a1906d6004c54280451526102c5478a8d01a60ce44a18a8f06a20274198842104ba02a621e894a80fb1ff4009803f008a2a4c20583390152250c03e40a9807e000c0548a85151a2a2c0098005008a2a4c19c86c908162a3c28287690156159421e842080fb2a145468a8f121a14143648a4d00fa0852057c3770ccd02ae1af83731376038a054c04515260ce4207409d951e14144868647032a09741f581590f820a52034ca8b091a32bc1348ced19ed011601f801300062a345428a931202250c2238045000a2a2c1558068808b283c3f086c91202293c3fe8a850ed20cf407185a5015e2a3c26b8045107a))) (q (ReplayFast.packedGroup 6 0x326c2498477095a094445b855d1a061704613801d11e2005c0fe8e1d0c42284454785051c0e01f406e80d708be081421e8ced1046008c0268ead0106005203eca850b7612cc0d080c10d5101e6123859680ef17a4549406b8006091c36c406983de12ac4d84067950a1ddc18540658a9e19f2020c54f008101863cb84ed028626da00ac69100b61e4c3d9805910820c5c49c805d020d00460088015042d013e2468269009d017e766826480bb3b2c132405b9b86139a02cced3024d015e284814880ab112c0a4405381e219fa024c5090d050116065855080871b6c2a840418fa6384a01fc10500e100de23e80de80632934020402b8ace0182010c4351525007e18d8198803707ac0274019951632bc00d40079a0615744ab4003800e000c0d38a94800f001c546801900b2283c3fe805d150d00660038a8d001a2a2c329836d150d001e02c8a8d00062a540d387fd000e024c00c86cf149a283c1928a86800f006402c8a850ffa001c54484a513f2008454880030d9e2a34542800715121ddc1bd89f90ffa129433c8019003e243418f8095147228cc1ee85cf111a2a84525891d0fc214d200fc003152a1b3c5468a8509fe001c5448777034e1c942ef80ff1b7201646e68d2d091a33b41208457116e249c64c8493056602646e080370a9e02ec369867b01e200641bd843d0a2a3a64549855d1a0606b40d78a8f1c1238445268741007e1c5c5458e470fc2283c00f87fd06721a7c09b889d109613040a083ab06ca08841cf8838803f3b4c00f819301060132010c35f105624544228798800f2a44542803100b2011441b89f513de2a34282890d0ffa00640018a95034e1b3c003802102e228542b6870f123a245c46288c70345008600c80450aae36e402c8dcd1a5a2a340018a95034e1234676824108ae22dc4938a8500620d7c03c800f0132370401b80071c0e384437e8e471082153c05d86d30cf603c43418e990aa6326c2ae8d03035a06bc01080830326189c40f815500863b4a003c019008a01640018a95151a069c542803106be01e441b89f513de1ff43678a4d141e1e64071891d122e2114260802b050e001c46c816e808b2a4402c80310ffa00640228383097e2a1a022c0590a9e37346968db9091a000c54a8ced01761b4c33d8a8d034e090422b88b7124e03c45478e0900ce03bc74c8e47104606bc0d680190062010c769835f0ffa15746818a85151632bc03481e7104e02647088a0f0f3203dc0138845108230a448a815500aa029c07d404386be1ff434f889d0f3100c65428a8d003200c43928501150d00c6549801900623b4c02c8d2d151a000c54a81a71c122a3c3678a4d007e01a441380991c2201642a78dcd1a5a36e42468003152a33b405d86d30cf62a340d3824108ae22dc49380f100ce3a642ae8d03008a020c0c98e47003d00c60018a95151a069c00c87fd035a06bc3678a9102560f3419c8a8f086a1454392820300fa1a7c5268429113a0f043a0803f0e2e01fc2988a8b0c460f8c3f0817502fa1a940e0821d053201dc1ca401f81ee2104077855301f6055200cc003151a1b3c542801915121ddc549801f0c7a084c27b8a8f0e9a00c200fc01915122a3400f8273150d00c604b8093151212944fc84df141e24f41f8401f80062a546dc80591b9a34b454681a7091a33b41208457116e249c00c8c9909260acc04c8dc1006e153c05d86d30cf603c40188003152a006454481ad035e2a14548869f150e0e7c00f40319da6391c02b4021951632bc021401980b238742a78dcd1a5a36e42468003152a33b405d86d30cf62a340d3824108ae22dc49380f10aba340c54380ed104e370404c805300920064769802104e6326c74c804d0aa6020c0c9876502aa391c08e402180323b4c02c8db91b9a34b45468003152a069c2468ced0482115c45b892701da209c6e08099006e153c05d86d30cf603c47238056803301645078db91b9a34b45468003152a069c608848d19da090422b88b7124e03b44138dc1013201242a780bb0da619ec0788053150a2a1c2e08c270ffa38742ae8d03035a06bc095802104e6326c5498e99009a0f342a9808303261d945488e470d3e04742da8ea100ca06041c6822102d6044c163801900062a5402c8a8d034e34b467680ed104e02646dc8dcd182212341208457116e249c6e080491c3a1574681804d0106064c3b2854f01761b4c33d80f100a6154c723811d1d4206040b5838d022606bc0d68a910d3e2a1454385c1184e0e5c2a58ec7151632b4317806b0192017a00ccead0c5a3ad4763845f0a0e01ac00c8030804336e402c8dcd1a5a2a340018a95034e1234676824108ae22dc49380ed104e370404c80490a9e02ec369867b01e2014c5438e1d0aba340c0d681af151e3824708808d06522a4c74c874d1d5a24e434a8a911c8e1a7c4758ea1071a044c31680210326020c022804d00b6326a03cc7fd019901ae54387970a22104c1d8406395122a2c0f38caf150a2a1c2e08c27193634b46088ced0631016e5468a850eee12944fc863f01fa102400fc7fd13f22a142528a8d1056217c00f40138a22004a02cca9100062a543b886d880af2a3c02880ef1c12384404683291c3a23ac0aa405598222a142db855501ea326a028ce1d08c61eca026cc11150a2a1c61385c108c101166578a8b150a) (q (ReplayFast.packedGroup 6 0x22dc6768028800b116c23e40038012000c037800480132a54002800300122a4412586d880132a440068a87151e0044004887910ee2a340028003010e0cc423e800b0b4600f45444011950e2a440018005001a2a345478a930076002448f8a850876104400d400d80122a1c5458a8d03fa17a45494009952a000c0028009065a004a005ca85021e20c2004c009000a0ce45494009801200145448a91000600b41f98a8d001a0044091824b152625bc0054009950e002400289dd06d900260048015001a2a3200ac009151a2a2c542876913ee1b243298761127500260028003065a0024009ca8f150e09cc54640118006001412583c502d90026002800315120f4400481371522092c54983390b6a25bc1f983e30017214c54840098022001426380031522002417b800a8013000c5438a8b097e0014549833915222a24095824b14222a345428a8f0a0a166c3f486210f2e0db42b589c913ae277c261800b001210f41ef83e70a4a17b40bc89f30e350026002833900062a4454489df150e1fa43cb862100be25bc11084bf025628441e582f305fa098c0c5823d0112067435a86cd0a2e00244b8871c802301b4543400b800a2a1c1b689df1516000c548824b150a0bb40d589b100e9001e545865306d900165468a951522004454280070006004c545800b05ee198c00c85ab0a6e2004124831d09da283c3f0884b000a0084234400b800e0044547801d0d922a145488003150e150421d80310f1a002c00a8331010e14dc03d82db0146072a00ec0070022004c54581a7150a000c54385410a6e13b408a8005089224045494015950e1e345428541149a1474050891f0f75004e0038011150a27dc39e4011800e0034545865306da2a1a003ca95002a000c448801500062a4c10f8a9105ee00645428a87000e21140098011003607e420886a10ce220b443c82110542143200dc7e1141e021c526847d016d004e0018a850876004c162850c802310d40018471093e0e1c0084007952a2a140018a91002a22445438007021e09cc3fe8a0f05ee0064549829100e6171440c83c70fc61f740088831063a07e43504007952a326c54480151522000c17b8019152600dc01c8ead19da391c00a84631c3a000c448854f182212346138a85150e170400d84ad0266011469688b7003e37342ae8d03003a23c444580531d32208c495802b0106176403280511082008c49c881f0d2a389402c803300820c5c70481070a0a243402e8ec11d86039c1d189a7135600fc101805f02ce32bc003403f8ffa283c54285bd06be248c48d8991096d00e61158046806f2a1c548800311220bdc54281a7050a200439a85d503d213b403a89b115150066548824d080d005e02488bf00ad0056543801504e62a3a00ac01500062a4412386d8802b2a1c00a8a8b002e2a24547855d18221234657804f095a04cc64d85b703ce010c69688b7003e37342ab8e471c0e2a142e08c2700c60064019805b0bb2051c37e804910820ca454985e91a0633b40388627103e008a00bc017151e09cc54340179522000c00b82470db1005e70e8e07002a2a2c54481e7182232bc027848d095a326c2db8043026634b445b831b0aba00e4681851911e2005c0a380551c8e018c0198e25028a21041948dcd150a2a1c2e08c2700462a240f38c9b1a5a33b401b4039952a00545458a8903d2047c1ec40379c3a0d4c312855d007d005600a8a8680673734052402395263a640264015952a01dc00a80231525005603b879700fe020400a8a93011212fc03b879700fe2a3c00a8081150a01f454980390e46188450885050d52043401988870bc21b3c385804b1202111c32e403380ee01fc0018a93152200cc12386d880671e5c5088081151e01e4035808f011601a40df891b0065008e3218a850eee2a3c28280031522008c01b8a850f2e000c28b84130a6d00de049808d08fa07bc09f813d129a240436781ad035e1f0c2ac85370db20182011c05f0c861e5c3108a85151e141400184110126023401b809f007221a42cf858100d21ab44878022806f2a142088643151e019c0fa808d006d024e5488003150a14fc29b84ed062601a2046c4991509022600186550c9e08ec23e813d129a240429b860909da01a2040c6cd135901fe03b8a1100062a44549805f0a6e13b418985bc80731be41ba890080672a2400183d70e461e5c3108a850a0a122435485d30306047c08686b1050608f426884a70efa11e440b8a430e2900565488003002a091c18983b0802b12fc542801508221e5c01980030caa193c03484ed0a6d00ce019806b022e01e4047808b0fba24f41fd80690b9206d448d8923007101f65488003150a14fc23e853709da0c4c034864f0bde04ba03cc797097e00cc0868a850fa211f409781ee80d72a143e8810080970d1425587ad03dd0056542841115121e5c5088a8f0a0a000c54880150a7e11f429b84ed0626104c034858f0a22023c32782d3025e012c0c1811f152603fc0a683d703be233425383ad121e270c26c835d09aa204202fc7970d86235c36786e8802b2a14547890d00ee2a3c5488e47150a10443cb850501f22a4c74c80150caa193c11d803709561f740fa806b01861d8a026c19b02d6016418b810700ba017c1cb8ead02a1008e03c8a90802b2a143cb80f910ce12fc608848d1a5a) (ReplayFast.packedGroup 4 0x151a000c0058001151600243298a95000e1824549894308f6240452786c9004a2a1c54586211422194c114800480170024000878b1515002654a80070c122a4c003801d03a6000454587070f7e07242988009016607e4005800708f62a4a005ca110dd21884543805f08b611f4279400980222a4a003c0010012001c5434009952a2a440008a8b00421c1c0d7801f003a074c32b81c7003618fc50a8a930012025c04f87230c2a1cc400c84c50ad61ad4375802f063a003441684e903e500266e68a951522000454580210e0e18fc00780291b7208dc6968cad003e15746818135003a002413881991116153c33e8015151e005c74c8e471046381c2b987fd19da06bc0d68c9b142a2a1c61387b5001600045458021150e007c00e865703a6071c00d86c28017009c1af8e1d0b86002c71286111082008c40f801303b2021200aca93003e00045458a151522005402f8a8680532a540008a8b00421ea4383402180020db4543401f952a069c22682b8803b0004544806d150d006e36787550a5d005617d8739002a198200cc4bf150d005640082e48027004c45f881e80270d4c01a862480232a5422681a71201003632b852d0475002e703864d046e381c54787b3028a024406e40099a5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408900400a000008000000000000004000000008400000810000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408900400a000008000000000000004000000008400000810000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408900400a000008000000000000004000000008400000810000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 52, 59, 82, 87, 122, 183, 205, 207, 218, 228, 231, 235, 242] 0x408900400a000008000000000000004000000008400000810000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0x10c169) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1141a1) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x10e1c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb9d6c236)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1111a5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045c8a1)) (.fork (leaf 0x10815d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb5d64234)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623c45883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141f5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcdd94242)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0xee1642b817) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e871) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11a804)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de39c678c7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee15c23817) (leaf 0x124818))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb7d68236)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11018f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 2 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1101b9)) (.fork (leaf 0xc21642b849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x72064)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac738e3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xee1642b847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f81f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1141bf)) (.fork (leaf 0xfa1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f18d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10a16f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10714b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d81b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x109151) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x10d1a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1101e9)) (.fork (leaf 0x10a17b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xee17c2b853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ea1b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb4d62234)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c62ac51883) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19623445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a473869)) (.fork (leaf 0x102a03) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae15c23817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x11518f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x10e1a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xf21642b849) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e80c)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x107169) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1101bf)) (.fork (leaf 0xc21742681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x16a2744a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb255d2b8)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10e18d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14e29451883) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1161ed)) (.fork (leaf 0x19226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba56d236)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf616c2581b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1131a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0xee17c2b847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xc217c2d857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6565234)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x108a0f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc6d8623e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c6786f)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x102151) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb4561234)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x101163) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10b13d) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbd5732e4)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xea1cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10117b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x121812)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x124898))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x110197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb8569236)) (leaf 0x10d1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xea19422825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1141b9)) (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc157b2f4)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2e45b837)) (.fork (leaf 0xb215c23817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1161bf)) (.fork (leaf 0xba1542681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb355f2bc)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629451883) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10213d) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbc5712e0)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b616c2581b) (leaf 0x128820))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1171a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcb58f240)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x105147) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d18f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13583a))) (.fork (.fork (leaf 0x10914b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc758730c)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10c17b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5563234)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10616f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11f88e)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623c45883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1111f5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc29833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x10317b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcd593242)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1ed)) (.fork (leaf 0x19224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb956b236)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120890)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1a1) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11e88c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x10a169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4781f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d44a743c1878a0f0416443c787920f1c164435592220d5222dc49d09521156488898088970e641cf82d088930b5c5558089011a0b44014804b026110467b28f74869b0d346d2440d869a368a203c34d1b4110061a68d9e87db0d346ce42e985d232d21f5c2e919650fa61748cb087cf0ba465743e585d232b218dc31b194d0f8e18d8ca487c30c6c65143dd863632821e8c31b193d0c7e18f8c88879f0c7c64343cb863e32121dec31f19050ed618f8c808767002c63c43b18656308a1d3c32b18410e5e1958c1e872b0cac60e4393863a3002191c32317e10e261918bee864b0c945f14343864a2f8218acbd306860c545e2438586862f021bfcaa5113d0df6552889c86f72a943ad4375955219521b2caa50c810c4e553831283072a9c0c1416f954605ba04ccaa301310176553805c860f0c1c55c435f92fa2db44c0435d916a27521adcaab01660d5e250812686ab268c4bd435385ae19e448e866c86a304ac555434f9b6e22dc6dc434d9b3200046cd434b99161d64646434983e62aba0c0caa702fe0602013caab024e009c096404586d201141b8432d945a277a193cbf917f60c863418ab0816f1a5c05b8ab2863f31f416c8c7e8637326c64e817f955e05fc3b88ab2860b322c5818c8c85db32dc65c82eb837a2aba174cca905be32aa092cc6918ce2bf461e412398a2048c629400b8016318c6288c5302f2002c194832b18c604946098c23186a002c195831d18c604946328c49189630f46188c21069230420bccc2715f230a2092cc5318a230245768c0a80170d2c092832b184a0ca460b8327180e0c8c5fb817905d60bb4182831b05d2002c7b98f71170d002e0058b9485d30ba45d1431b863e2eb2182c31b17750bb61828bca85d70bac5ed417986422fa2092c32b06520c741918325187230ec6138c291846304c60a8c091816300c5f88be3024a0c541768bc3178a2efc5d98179176104965e98bcd179e0494196434b86560ca418e8c4d189e30f41a28c35184630541a4cc0117f22b9c5fd4345987a309c57a8c2886870d0c5d782d517610d0e1768bb2865b1c1c555432b98320b7460d4329863a0c9c602431d86520cac18e831505da2f545eb8bcf17862f145df8bb302e22ec2195c32517c90ca61918bf2864f0c9c192832117cd0c9e1918bf4864b2f740018bde86472fac16b8bec86430bac18e8bd885d70c141758bc8860b0c6c1828bb886370c7c18d8baa863f0c7c1908f711ede2e12190c00b17250c7e1748ba0863b0bac18a8bc685d70c141758bb6860b0c6c1828ba886370c6c18e8f6f1eda2e0a18ec00b17210c6e1748b9e862b0bac1768bb485d70c141758ba6860b0c1418a8f6d1ed62e0218ac00b171d0c161748b9c85db0bac5d282ed060a3da47b38b7c860b002c5c542ed85d22e62175c2eb05da3dac7b48b7e85db002c5c642eb97360ba65538b9680172a8c5c4400980122d0400542e780122cfc00542e580122cf400542e380122cec00542e180122ccc005400780122c740054005800a2b5c00342df800a2b5400342dd800a2b4c0034003800a2b44003400180022b3c00142d980022b3400142d780022b2c00142d580022b2400142d395522a9456142d1954e2a8c56042cd954a2aa455f42c995462a9c55e42c380162a8400442bb953a002a159ca9100150aae545800a855328e400542a79372002a152c9b700150a8e46280068543230c00342779182001a13ac8bf000d096645e800684ab22ec00342519172001a127c8970005092e44a80028487223c005423d9116002a11dc783000d08e63be8006846f1dec00341cd8ef2001a0e4c777000d071e3a48002838b1d1c00141c18e8a000a0dbc6a7000d067e3528006833b1a74003419b8cd2001a0ccc667000d065e3328006832b198c00341938cc2001a0c8c65f000d063e3188002831b18bc001418b8c5a000a0c2c62b000505e6314800282e3189c001416d800e18940024167800e188c002415f800e1884002415d800e187c002415b800e18740024159800e186c00241578006186400041558006185c00041538006185400041518006184c000411d8006184400041198006183c00041178012182c005411580121824005410d8c0a0022085c601001104262ff8008820f170c00441058b820022080c55b001103f62ac800881f3155c00440f7896e002207ac4b50011037e259800881b712c400440cb895e0022064c4ad0011031e1968004818b0cac00240c386520012060c327000902fe1908004817b0c7c00240bb863a001205cc2eb0001029616c8008813f0b5c004409d85a2002204dc19b000902560cb80048123064c002408b83220012043c18f000902160c680048107062c002408182aa000203fc153000101f60a8800080f7032c00240778192001203ac0c5000901ce061800480e30304002406f817e0012036c0bd000901ae05d800480d302e40024067810e0002032c07f0001018603e800080bf01ec000404b80ea0012023c073000901160388004808701bc002402b80da0012014c06b0009009e0338004804b0194002402380560002010c0270001007e0028023000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ada0c1c17f03050bbe00082ee8cc7253c55b44df89be2ae20b0c2d902c10fbe1f78ab687e70fcc55b43f587ea2ada1fcc3f9156d198616f878481130b5c044465f85aa00b20fcc1f9155d0cbe002832e89cf139c55c44dd89ba2ae2271c4e3157113862708ab889cb139455c41f583ea2aba0f0c1e11559076e0ed8aac80f3000c03c41d783ae2ab20eec1dd1559077e0ef8aac8cb70b643a74245848a2aca123c24715650b6e00382da8493092455946558f662ab2329c7ad1559190e1738a968013002454f46418fea2ac2094c1291555049e0938aaa8b1f163c55d46358e3a2aaa313c2d70cd9181e38b8aaa87971c7c55543978e362aaa192c0090c0d035e1e580d718e204946338c6918e61cac5558c5318ae31041928c2701de30a20bccc270da230a206bc627072e314c6288179072e314431380d7064a310c61583950bee0c9c1c483430c160e145de8add177d05e661e8c4102f20c9206bcc2701ae30a20ecc1d9155918ce4c786bf06bd18c607580e7059118be42e86810dd118b6557817b03fe07f2315caab058e014c09344bf897e0b22096c12d1555182e3058bd0872f0e5c62d45a58b4a3ce2314c5a51e6d189e1cb8c5c864f0c9c5fe45f78bee3032312cab301660b1c1204623956219fc310cab1104a1fe230fcf13145e3c521d0ce090742382a30ecd411052350a0e4cab11566208c3fe81c91039186e72d895f1cb9186615e84a50e2a04a230bc00505a118566bf82bd1af9184e6a78d511a82350c69a8b191a59184640a8ab280ff0dc456d836c80fb01fc03e83488c1f0c0c1f8405b80b6194c555460d956e0edc23983f8876703b42f2829083f707ec55743a795720c0c2d184de8727151c0d3851e868b1e243c882cc858b2a3432142bd857a0b14559887f15550cae14b8286865308cc11882c8863f1e4c3ca82cc863b2ae425d852709bd0c6e16a8634860b2acc3b6882310310ba648e8919059904c6555835115d604c2091c433085e2b12090c97f16e225ea005c3050c1a0ba418d832319320c7c1d3839300160c74194832b18f2319c63d8c27068a04846148c690dae2fea090cc01182a048c6148c2718d2319c6048c0b02421bc45554123984630446108c371892048c62f4393872630c41d9812518890e9e1d98125074e3124630800b18f518361768cc2860b335c66a860d198a0c14663460d864632541f183eb079f0bb46604323879e18341cb8c6106460e9c625460d98ee0e5c62d8c5118a631d46348aff18cd0e5e1918c47188a0d14192c31518590c8e18a839318650c561cb860d0c1e0c8c192860b0629183e1938bfe8c1b17dc607460b8c162aac5e68653179d182e5e6805b179d18266c580071b1918166e280051b8d180e6e988d91ba918063008aab1d2e129474a46019d2a26cc74b45ff95723c2429c8f0a8b4b2aec79a85a51e6517ee7aa82e71ead0ec67ae80091ebd0e9e1c98c37076217dc1948c1287270e9c2fd8327072517ee2fb8c108483090455945f9955e080c02684b48bef302405a8c0a8beb319c63487370e620b4a2f9ce031c2e38647048e0b1bfa2cac6fa41f78c761b920f9caaf03e602140fb45f185a617be16e82d0868f0c3c1a382ee8bdb233c28345eb8b4a165a2eec001067217722f4c905158d177e47688f70c9e175416988fd158d175647d85d48bbb0be417745d993de277a2ebcee709de3ba22eac90105a5174e357863b0c69173655881cd03921fda2e5c7f3156117261d783a505a114f629e80448b8f396c72e855f12ca2ada2d2c5a51571164e2c98aba817b108405e842683632ab40d8852d03b50676555871b033a171639282d28b870dc40228ab909ce137c062809505a1170646588d10599016e02d8aae898f036406e82c8898b131c26282c8833b2aac38d819d0e2d16ee4a68ab68b67168c25d85988b53258c4b382d28b4f2704504437f956e09d44a6830706fd162e15f8589834612e228cc3bb0a31161e4ce89a9158d09766a0825d1a85161639c873b158d160e79d85bd1e7916064f189e9158d15fe4df89bd059915ee6798d088af32d14390412f825e2aaa2bbc4f5158915d64ec8b6913b915c655582bf026115b637987070dcd15ae78e82e31e3d15a655582b90261159e15b85148acb12ec2cb455f9cb610dc72e455d9dce3ba44f789f105a5156e1dd859282571acc55540b795562ba409540b5816a02dc55545599c5a390a2abcea305c23a92291cf3f0a45154e55582bf0255154640f8ab28a6b12ec2c7452f9162092c4ed42e585ca3d22291c2e51e8d0fde1fb8ab6849f168c2cb41c5849e071211acab3046a2ac428ec823103d146e356866c8a33168c2c841898aa606221fbc3f516460fda172cf4305ca3d1228bc6b90dc91456114828483fb07f455745078d6626ac4bf450590ce2ac227ec19f04720b4a276c6e5169e1b8a26cc1b705a507160e282cc84a735041298d4289ab0afc14744d38b222aea265c33706620b22253c341094d132616c87550f121d3a25cc28f162e0a2225bc43508620b4225ac1f7155d12ce4788b6911e9070e2f1823103860a12258c8d3145a23b2257c5a30b1d12a64ac84a8895b0f641ed82c88953257416944a786760b2224cc135026e0b4223aca690b2911b62dc858c88bf244c48b82cc88bb16341e2c3d507a60b2213acab7129a) (ReplayFast.packedGroup 6 0x83e114820e8fbb2ab40ed8b0103c11f6e55b830108620fe23ecc045096d06b60d682c88f17126c06a846a8f0f1e2c3c382cc86230bbc1a3831111d91476559876d0a391ea642d878d10a91a0e34488250aa315445ac8682841f03843d442098412083c25b44bf897a12fa3ebc2f705dd1f560b481de8fa32154114887515651f2655d85b90b1a08bc11682c88f8300d43d647bd85f60bba3dbc1ff040612da3dac2f905920594261822d0f6705f40b041d783ae2c1c0ec47b183fe080c16847af81da126c23547ad860614dc1b445998986168c2cc47a9856e0a5c0d182908b5b16b455c479f955a00ec10181dc837f00cc0df865e8d8b1b1431347979322122455b47919cd239ac2af8e4f1c6238ea3b3cec51db1100675b8e8b08011d867308e748ebb38dc728473f9c6e392a38ace0f1c491c4e1a78df88e1b37946fc46099bca37fa301c6090c051c266a38d5c8deb351c6b146f18be234c2370cd1b1a611b7e68d8d3687cb0f9468442ed85da339236dcccb19c91b661768cde8daf332c66f46018c023bb438a8ed68c03180438a8eda8c03180436b87131d7118063008ec68daf1b5c200870d1d191b5e30a87091ced185630286f51cc518161f686f11c990fb61f686e11c710fb61ee86df1c4d0f761c486151c210e261a786051bf50d3e1a7838907ba0fb46d7434f869e379a1c4c6c907121b6c6ba46c98c161b646af460b8bfe1b5c6a445ff8be21b2469945f18be2182c68e45f187ca17fc68543e587a20f9467a43d185da0f4467042ed876a0bb4666402d801e003416a8055099600b21d2c3af11fe24241d285f08e4322243b34649936a192232ec9b50cb9196654187608bf72a3c32c45f7951e243a2dfca8d11411696546875c89572a3439f42cf951a287a0bac2cf02e90c662558318814312ac05040638956018a18bc5bf062d061e2df8186862b0c543904343862a315c1a185fb18dd0ed618a83b50bee31622b5c56b0b491c762b5871c8e331c6438e478f9dca3be23c2cee31df11e0e7728ef68f033b8c77b477f9d7e3b4a3becebf1da11dee740840c8ef3396473747779cae39ba3bace591cd91dce72b8e6c8ee338b4722476b9c5e390a3b1ce051c351d7e7038e1a8eb7381470e47519c0e38723a7c3e91be10d366b4834c8e9b35ac1a6474b9a7e354a3a4cd3d1aa51d1e69f8d548e8b344469347439a2634a2005c00b1a011d060058cfe8e43315c1da43158e420c5461747219856310a1d8cf4d07610fae7a583b087c73d347a843cf9e963d4206bc0d719d10e1606b8ce68017035c0058cea86470e1466740d78e420f3c1f583e301ae0c8c64b4721870a334a38fc38519a10ec67a783b085cb3d0417245a59e62169238ecf2f0b4918a679686288e373cac314456b9e0e15aa38ccf050ad517a678185e88e2f3c042f445df9dfe177a38acec30c031c4c75a440d9d261032203ce91080d155e74785570c023a722abc5571d551c4e38687131d12180474c47138aae3a9a386ce730e13397c37ace490de338d4370ce230dbf383430acdf70c0b0d3c6f143e99b6a0fa21f3cdb307cd0f866d883e08c0736b41ee434f87da180c3028dab069e36ea302c6051b91180e3018dd6869b35ec1a643bd9af20ef21cacd77072918266b9838887db1b6c1f686091ae218546c046098c12363a36dcd5b0db3351436bcd2f0d933464305cd070bff33c41f2ccdd07a30bb466443b598da0d0a176c5fb05da0f941e88c8f18d60ed2176c2ed197517ee62a85f7985630fa193cbbf064d10465de8326876310441d885fb1eb50ec61d88f62882310442fb85fb1eb117de1d88f608ad715ac78d85ff1e2115ae2b58f248bd317a478c85ff1e1d17a62b58f228bbf177c78b85ff1e19177e2b58f20881b10343008ea0881b155c7574407880e180474f44078aae3ab2200c4010c023a6a200c5571d510fa61f48401069e370a200c6051ba10fa63018dde87cf0f9c1f4834f1b810fa63028dce87cf180c6ee43e187c20f9c1a78dbe87cf18146e643e18c06376a1eec3dd07c20d3c6de43e18c0a372a1eec6031bb10d361a683dd0c2a36221eec6091b2d0ef620683bd0c2a361a1dec6091b290e5620383950c2a36121cac6091b250e2620083890c2a360a1c4c6091b210e161c283e901ae324c1f0438585da32fa1a1c34307ce0f741de8c9086870bb465e4327872a17dc193838906860e1430544a59366129455545d59042209441388230bbe22bc169864f11e217542f446c1805604dc025814906d6264437445d3868a170416686510ba5117655d85b908b9176645785d88d5f000446488b11131165e402880113a90d1e00083468acb2aec2d185648a332aec1dd85a30a322c5c2cb46ad8a322aea355c2d50ba5146e16b851a846b08a411a46a9942e2894507432d86220cb2353c2bd11010f5e55d83d708d91a9636987cf06a51a8e2158aeb08491a863738b490dd917f64be8b55130917461438b0b051514ae55887fd16961fea173c47905ce14ac2e885fc8b232aec2cb8b170b2102de05b812e819b0b7406645958b2a2aea2c6c58d15751a7e2cb8aba8d3b2074559469b90322aca34cc7f915611a5e3fb8ab08d0b1ff4558468390362aca339c81715650fc61f88ab68cdf000444c466d85c628fa335c005118d19a617385fc8ccf0b74355466592a2))) (q (ReplayFast.packedGroup 6 0x187469a8d4a93c31c5c40cc9131031274e4d58aaa939b26145a8897a9393249449482cc938f2354492897c938b24a434986268a4b00cc1b445218a4a1482309cd510c2634ac69a45b3877616e42d949c3851a2bcc14249bb81d2197a4dcc2c9098e197a4dbc63b063516a641585a905a526d64c7897c936303944d845779dce3ba42eb8576936735044188d428eb32ab414b81da86d70db458f836a8c1f1e5c4c7860f156d088610f8221158905ae0b58759155926c60578088819f033c06882c8929b13dc16889ef129926962418ac493431e5c4c0499f9cd23bcc73e8edf080e266e4898ecc93330c34215499586e20db431f89918f2e1b924b7cb1f07e925b636a86d3059925a655b830112b525960938af102511a8e45b86a292bf109c592842492b72adc1fc8ae507e52566059842692af1d5c169495381662aaa4a8c85d0d021b924a7c003087e0b424a6c00305a5252e55c83030b852526459866e83f32abc0fc8ae103f5251e0128130928b2ab40b581dc928702cc094494186a201ac093416b82d62ae249fc931004e02f416847f19bea38543e5cde10e191b1e36387f084571f2c1158ab292632aac09a892f815204b2111cabb045211b210ecced19de087411182d08b8b1c8c2e243cb83b202440ed439795560e5c5a683ca925b0bf41b8492b827204ec5624927818e0b4229acabb0b4614d2491c36716520dba490c2df05a5222630f88889117187c45c84111c3238ac709888a86470d2c66d8aaf155a331c103832319c633da40dc61f1172104440d48138c3e204a3bdc8b90ef5100620888b90801155e45c85568e3f0d2c38f46039072180a1a7c34b10720c9c1a78dfe87c320e41f0460b86960c9c3058d6287cf20e41f3474f90721d3a1c2c34b0709246e1a5832285db0c9c1a582ec81af0d2c06b43ed864e20e41a583ed1c950e261a58839064e0e22389c327069620e438946f186960c9c37845ff86960c9c2ff4605864e20e41a5860487bb0c9c1a5883907ba389236cc32706961b62364c34b064e1b2248bc3270696182c6ae43e586960c9c1f243d186960c9c1e843b586960c9c1da412586960c9c09245f186960c9c2f88d368e8b002c3a2474380161d0a38cc61f0e3115ae30f856a8e3b187c38e45e98c3e17a238bc61f0e2d1dfe208877e8efb10443be44079172101a206c8b91d06103248ac4111d75244e2088ebc8d6f1adc35d82cc921f06d40dc82c8921b0a3457d828e920b2ab429b81d9007a010427648338c26345468f4831906620c416941f583ea2c340fe49019c120e9470548f9873e00e41b748f586720cfc16448e198d21cac633486f956e38cc2af886e91bb06ec46dc2b70519234e556863b10ce194a463c3270696336c1f248c5931e1af44be48c387360e7456248c19346261a325c64b0c720c6a45fc03d0a6e078a45ec61f1dc222143c7871d0e2e22b6172871b0a4622b2308c67316be1842453c31f14111f2e3e58ab08e832094344869a80170d2c3a088bd19b222ec453800a917b0e1400548bb840e3312208ceb113823aca1a5cab919163234208834b156110460b58aac864f22ec193863f082122ee556841100820c9a45cce8709123a12456cf530761229e19180d6914b1b1c34786269147034c15f884a891706bc01844818902122c56247d583fe1f52249c49308d52046069881091430fdc3ed82d0911f223c4ee489f80a626ac555489d9556226e36386cb05992266166857f0ede1322087c10f02060fc2018c0310cbd066639281990dd5225e5a386e68ff31c9c3948ac6833b2adc18386810b75012655582d30c9e0672017c02f0092197a28dc68f0a351c1e29c8ab88adb1bcc38387f90ad9225643688670512068c55642398c8208e434c44898912266455b4893806a197a448c19b03321b8a447c25513a9223615f8aaa911738a440dce411ca6206a290c521158920d615b883491133b843c78813110b3bd476a8edc9107226c3374881875e0d9a43fcedd1ddd0856676821519dd20ae6a0882b1a8521ee66d86d690f307ac3ee48738a6621ca18acab1104a19fc18a48738b5619a2437ce3b0687393c732431595621a5c5ab8698824b0c54092834290c3024c3d8485f9bd237f23ddcced0f7633ba42ccaad034600da1fbcab7012610d41fb420799da081c67744439cb6110c72e4037955a0b443d880370fb9214e7648edc90a32aac0598126909f0f3c1f5482d9a2e347a2d4cd41105a350a113ce5b0b523972112c225044e0b22426c7550599212e14b81a30511206e3bc87910ef639f43be8407103520f6410883c8d3b2acc411869c908b2114555484985a612a44568954908b0afc093483d904e2b1a41dce531cd120e66d383071b5120de15f883583760a12417c2b90a29207e07c8ac4903b285c50c8ac690371e0475e881310333b3440bcedf1de5205645a8a2d11ed204e38c871705ca1c6c1e7852307d5204614b858a901b2094169480b904a199a403c2b915551ff668f8d348ff719e431347f9968e1baa3fbc6750c4d1fd61428b0905151fce39286ea8b9b173411a47f18d22189a3f7c68110ce1b923f6c295055e12e22d6ca690b5a2ada3f4c90712062b1a3f2c7230cf61ba2341c68315651f8e2c687e18b722aca3c3c85b0f0e21523efc52d007a0da2122c245160a091a34ec76d0d39) (q (ReplayFast.packedGroup 6 0x233e4cd8ede9193232446782cc96c32aec25d8b5e967327bc55c852716712d7e55d85b90d592d765a983688a4b121c2924b5b95720c0c18e41ad836606b25abc70d16ab1c243014b4b95720c0c5a54b538c7e01045564b4f857229543fa4b4b8b46139a5a4c0410dc92d1e14c812296870c0c1b84b398b460c0c25d84e687f712dc1dd83fa8bcf179c59c4b419a82095c6a14b3f857203b43fa4b3d8f622cee0b481dc8cdf0b344e4866e967303b441a43b581de2aac62888e107a105e61da80ef984e30a40bc80ef15552b5e6908d3515ad156e2dc855a966b0ba42fe4ac981662b22599c86d1c012cc62d184bb0a6a2c5434f4b2d94e62782595cb370b252ca63e687cf05990ed61da812511c2314a592cabb0bc608ac5148535156e2ac43e282e896471a544aa4b2193b62dac4ee4b1d8056012c1b64b1b8dd61ba451f80410fa20762545c46f1515248621f896312410dde18187ad06ee0d9a58cc16b0d092c4e70485c91c152c3e70b85f31c12382c4848de911fe26cc586c3951a963582585ce09161325347054269955a09a42e785db0442076a583ca451d9128e644d8a38960b0e341c1836c960718245314a958c422a5257fc16509bd015602d805511e52bf61f8807507f1155e55f8557069620e419386151cf50e5655f83948c072afc30143bd957e0ef23a6cabf0e990d3655f834c87132afc1c44713957e1c4a1eecabf07b92be602d88f2941f1acc5074af786522aea490c92105a12bd61dc8af386160bba578c4bf0a4e147a042c0850106077a444c91511123b047644aef856e0a12576c0eb15d7014c32f486187f20fd417e88608b43168433448dd8bc62372574caab016627fa40cc42b00de10821dbc473076e11aa3b5cde91c0617cc3a88e2b0ed638fc3b98e5314a239a43c08a731032204a573c6b110ba2152572c61b1c8d20b66a786130c3a20b2570caab00b204c256ec5391382137a56dc8311561237646e8af310691efe67687bf19dd242670489091c152b5e6a68d150dc12b567788ec10ecd2b4e7738ee913e22ad2568c4df02d705ac5584241800a0b4a043cab30572091c0438240959f2ae418e8527159b02542734acb8fa21902564c2b9048121fe764887e934b12344d24807900e1fd2561c53715592b0646683548e6714e455c472d8e5a1ccc2ae4abf9ade1f446b640d781ae336c6714abd9c42387c1df891f156d2ad677386871dd12aa635c8352954f11ac23e847115892a9629382f906d12a8e102820115892a8633b8626953f2b1c4138a650d312a765098b5d14112a6e239830300892a661948a5b02c12a5e66386db155a33dc67c820719b21b5a4dac2e9136929f61dd8a29136a2ada004ca7d00112a5611c82d295272a044ea4a918d622152547ce651cce186c723873e951b010418d46ab82a21aaa545c4791589084e33e87230dd5082e1058213096d1aae1a286aa94c7384c1d087f08e970a1c57b828c8e8f1d2c3a38d411a8634e46968b191a55244e2f184c50b191dfe52d85a30b211df65558c5102f204923bdc77b0efd1036206877e87c310343be4395872a0f821c2c38519f5035e06b8cfc8eff244c3bf491592263b3a1f4c5571cc239ea1f3c3e710720fa46f9489d87ce37ba436c3e71bd9155e2ab8914880f39fc20347d381e2298a35ac0ef0d6a2aaa368c0ef0da22aaa3e8c86d15611b3e07786cf1555038e4b680e305120afc44e452f8fa61e3442d87d08497092c458852f16b2277a3a9c753156127d61e689f48fab1f5455647418e822aca44ac85d1129083e2f2820e8fc72aec3e987c30fc51b163e786790d8906fe1a081be849f2aec4e0824f1571295e0ab8a568063014c01846c792521b1a4a6c8ff0b922424490468789f225320fac1f5155d122e06e848a8ce31f1c33886870c4d21ce242887285d708ac175884705090df6183837c81330c8404c409786422a8c04b46db8e3e1b6a544c2bd10ea12e2543c98f0d662602542caab014e04b2308c61115652a0e46b88d5059904be555812f15ee04a253dc0fd158929e655d85e30b1d29de26282ee94eb1d543204a739cfa101a538c9c10b1d29be0dc8a6d80ae197a535c53b0cd129a63de82c894c703cc1644a618c7e0da2321ca670c851d4e3a988230d09297e2f289cc94bb295c1664a5b8982130c16449f7956227dc32046378c6e0c6a52cc49d08d5295e0a9811d0f8a226222ac98f08a9295607280e90591294e555812d15c204ba528c77b0ef9293e23f8ac4949b37846f4403181a2069401843ad946a0eb45624a4b87a20f942bd820719b129264c78980948f3994522c9151cf2155a10bcced042e33ba521c1430e562aaa520caab00b2154a122c245156528fe3748b430dd528f63cb898f156e0c0c1f74a3b98d2319c0a188e1155528e646689ab12f528de46689cc875b38241d68e0a946b382c1d48e08946738245958e0a8ec31d842004a29923e28a2517c12114530eec55b4a25958a150410284b49447235418f4a219576163c5978594943f1b54369857e94371e4c4df8a08941f26ac503c98f130d16b62d68ab09407272416688d512f51fde3e386930fed1b0e3618c29024a314c62888e101a630f41da49ff95560ae4096435d945a0d724fcc6b90cea1f1c4e249f796be172a4fac3bb156e247c31949f381860b424f4cab31a56) (ReplayFast.packedGroup 6 0x144c115850f0e962aac45f81650c2a142c288850f08c21f4c2c6841b05dd084e7238a210b36168c2cf84d71d8238c41d68ee7118239c445c836d00fe00ec02080351692075461e86eb042611743f38cc7152e1c946958ed51a8603bc5d58d391a421b846a789e90e121bd46b28603072a0ef444e8de90ebe17cc30485591746384c71f8baf1ca638ec3bc87911c9e2944539878113363b7c779871d05ca213c291871b0bd23bbc76e88c71d912afe3fa8287021a027455ec1d10532292c53dc36906da037c53d4a4b9576166c2ca810509cd231e5228e651cb6397422189209183142c2818511145a11843e9845305de0d1c1b888cd116e03f44d58ac5075223da45fc50f0456140c0e68ab10d021444289898f117e263c55d850f0456142c510859f0a06222c55886810a221ad446087d105260a5c3728b5306d20db406f80fd158a151455748c18d6a263c287822b0a0607345588513051a22f40f58aae917f0cac14387d1117e08ac289850f050e1f443fa809d021a0cac55d850b1442167c281888b0a2203f456280df06d201042768aab106e2aba45fc36d008213b45558837155d22f645f81df03c618fc3f748b981fa2aec287822b0a1628842cf8a2d0a862b141d488cd135623c44c1865107ae2c94559488b9576166c27481050b29150e2a188c291132aec2cd85b10b2920e62cd859f15891dae2d684de8c2b24444d38a86889b2e5455d86b309da23045a980fd06d21134545859b0b1d160e031805d8252016c02e4557957a160c3b544018b062222077cb6b01de292a1a5cabd16d603bc2ab4327957a03bc5b58abf080220e4193834b0c2a39d240dc5831179204e55e85831115187e5b580ef118d18062c1881a8bbf160c4094411957a2dac0778abf0c3e0d2c20888b910720c9c30085de8e2b2af438a434f96d603bc55f834e8c1703bc5b5860a8ee32af43b84559957a1562176c0ef05d90fb655e80ef16d62afc1f6438981de2dac1c4471381de2dac38946f181de2dac37845ff81de2dac2ff4605957a2dac0778abf0c090f760778abd16d60f7236cc0ef0db11b260778b6b0d91245e0778b6b122d0f960778b6b07c90f4607783d0824b03bc092457b96d615ea2f8cb6b01de17c23a2cb6b0e89002e5b5800b1a2234a2172c58305c9148e2c18522975f2af47144bad96d6343a5d5cb6b1a192e8e55e8e2a940b283c55541cd940a07325a4cba306e1281629f8aae91832e545a4836c8907233446041cd8d7e140c2858ab10d02073448f850f0fc621745688483039a247c285850f0445120e5598ba5105220844128823123e142c28787e310ba247448c831f172e0af443a8877100a20045558aaf0a8a140c288850f119a263c42e8a2d09061ebc5ca8a8b140a052c5d54483824226745d682d3175e1f7c246892b023e120c5628aa305b52ebe340885d140a065c3724bad915e223c4eb89fb0c8616025d5c20105260b6a502c85d0c5e281435046358df61c044764579955621d42e285790c692ea62bf876f13a92e9e4d78b998ca223b20e6c50b0a1e07345cc8ab3157618cc1e68ba50a2218cc5ca8ab10f861a0442e85030a26263c35f88cd0c5e1b944c38a0f16a61294555836908f211bc2298ba715560c7c5578aa10a8a02d4545814b14a52e9e42a82bd155e15145518a8b02960a4c0f182db02d620a43424ba59576166c2d7869e97332aec285850f156221743408633079a2cc43f18b150b5a190434c850f157618cc1e6850b162a16b42888681131e09d45cc43df87be14d212cc89109520b4c12c8664962b2aec34f8b150b1d2dbe13a8b6e974712245a447eb84ea1faa5d0c7370dc52036411880c973f263c35f897c805b00d401640a7814e04a2358c68110ba1ac42e286ed0c5e28165a988cb89120da20b0c16502c103ae01a80eb005907360008abb0a16140c28885130a1e28b446586331746281455785471162220c5ca8ab110ba1a041e68b9f0fc62acc56881cd104a0b4c4c786bf11222e843174ba38c66232c0008abb0a16140c28885130a1e28b455789bd1162220c5ca8ab110ba1a041e687e3173e2acc5688597172d2e860c988f295a31a6429585ad15a12e7e5588abb079a1f8c340885d0b721f2434f80350b5a0da457686410d32122455586b10fd52e7601a8aec973705ac3204b9984762e5431948c1931e1afc4604b978d7e215211dc85d131e1afc3f541cd839a08ec4ed481f89c6207c083c4df020e138a5cac47b0fbd2e4e55c8abb0b361a7c08284e697232dac55e80ef07121c543a183dc915b160c38e88ac971f26ac5c6c8cd12fd2e2e37a839497132ab401e8b82970f26ac4668120970b2c9c1b342f185a2112c178836e97072ab40b28b818a6e07625bfc87516fb1f0c3d44b7b894e2bc224fc077009627ca0f0c49f0649025604d809503c12dde29b83668e8728cc6fa45838b063cec5408f3c8b07160c559461396d6343c3a1420b9a76184a104c2090416048a12dc82904b62aca3f5c7eb0c5e1b9427ec19709f92dce0d48aae909b18ec4264b6f8c8213f434c418b831605c4546853706d91ece0b287b296d7340c1158d0490672acc6968d3910652da655d85a30786163a5b3cabb079a16e4595cabb165616325b2c1490251011e02382d0960f3b747328b0696c700ec1cf836a80430c0c52d802106d1)))) (q (q (ReplayFast.packedGroup 6 0x2a2c5ae424994fe0d7211ac8cd141d087e3508b53043b232c374421390d6219456341f185260ab414641cd8e261c52095ce5b08763972086c9e713da2b1a07ecba90599037e35c87f6819723cc5a288f6813b0a4c157828c812f1f1c28d404995761444289809d0462012404b898f0196247c1e280350cbe2334557889f00a604ac4c140cb81962aba06dc8ff05a5032e287850b039a2aec06f809d00922e944c78ab10d0208a455985030a22144c516853f0a8a041406580db06521ae435e86b300020bbc2bf82cd155622dc07e876f1022162c15f8a930fa20a642f5875314f62b14310804103a2125437184e3029a24bc34340db8a8e23342a2850f0a16073455d80df013a01245d2898f04522acc55885030a22144c51680cb06520bbc45b80db012e073455d8049131e2ac4340803d00821b943e8858b170e2aaa06dc36d14f60a642cf82890b161a7c15e81eb15562a0445e89ab0d3a05a406d410585260abc14440db874a23da065c0350cbe29ec0f882990971027e48889a31305025e55d83cd039a01245578abb0a161444289850f0a7e15145d2809f05320a4c04b40a595162b141b880cb08d5027e1448105055e025e5628a8b0925018e01a865f07020db2024cabb013a08c435a8063131e012448f83d3043a2602024caaf1bc207346ac8abb013a34543a28ab104522acc30e8d2b0e920d343a78511049230f40bc871f01ae2eb46918d391a9e35941de886d012e37d470087510d6a018c4c783111c8e2334738804902d205ac34080df1e52142c28182071daa027c17788b706162e1c62980a512fe3b044d4899d01b621ac4338865198e04341098a9701de385c5d58d210dc22e8c4f487090dea1dc430183950e1a37a438a8dfd1c262ebc7208e3d1ca6393c3bc879114a229cc4cd8edf0f1e336c0c4421d94aa274a109cab11c12382c48087e91046299434b418987da399c5228ec9110a22b42f481890ec20c9c0e7c55f1c6104366338a3b02032c7416840fd916e276c5ac832c81b72ac456886410dca1ba441088251046299c49c8937032e0b4c06485810cd503264128823107a23f416940a58d6a018c4c7835e813f08c452a8b871555025e288850b0a06143c1c98aae80c71444124804902d2027455d823101be142c2818a2d01e61f4c25682ef116e0d1c11887d3000203b455586b515621a041148ab3131e114c46689ab06e20da447688f7008215b432883a50dd60d4c16687690c6a08d202ec8290e560b6a024c0490a8a2aba024c6b51576027455886810a0601244c785130a22092458d8265117a040413782330462142c516810d01d22954130805d1576142c28183d301f901761ef85a30b3e15bc06482ef014a086410f809f04020b9c185854b05a2155405480a100c6025c06683fd00b9032655d81cd013a08c402486b515621a04281898f0a2614441248b1b04ca22f4080810d01d229541308c531bc235641148ab30c3a34ac68a86c30e3e035c5d68d231a72353c6b283bd10da39c461e826f0e8a1d241a6874f1e52142c2878a2d158a0eb453d814d0ebe00ec0e78c67198e2a5c0778bab1a421b844f487090dea180c1ca8de90be618245d18e130ee22ebc72080c907a60b9a064cdf50e1a1c5471e8e550ef20f4c17783a308fe032406d8e311cb61d747348a73081a08740648c53040e07b466d812904261074723421d99b20c44723830b0426152c10e85550152160a1d1c37101960ea41d188cd05de22dc479805b025202a43d88aae87bf142c28184de862324444d1898085cf142c1a342618a16144451686ff0e0a0f144668310849303fc3ef410d95561ad45c340498a06142c55d809d0ed608c406f85110a262e5407987d3095a0bbc45b80ed15561ad45588681145a263c2298b1b06e20da43918379008223344d5863511da23dc2b688ff0b9a0122082c59f05cd03f655d859b09d204142c8409d839a142c28185110a26143c07e832b0fea0a1c086809d15621f4414c8681157e222c4c78a7b008213b45558837155d084e07a80db18ce396c5c88e650e7e29143b089151d963b84442878f0e3a0b9442785230e3617a40c4ced51dba2b5207ec6b501be073428585030a26143c4c7818901fa0a4c14682af155d062655d810d0216270c1468b2b0b2a2ac43e8891f0b5a168c34086e90dca2b4413a84fd0c8103f607e86b50a16140c288850f03122af40e685130a1e1d2c5c38aaa8313263c35a850b0a061444287888b03121f4414c829715621a043728b5314f506262878503131e1ad40e68513051a2ac445e81eb155d060e38d852281fb263c35a8abb039a142c28185110a26143c516846101da114c2c7858d15560dc42cd859f021603f42a18ab1119a2b1434083a91356113447b87d1155e22dc14681eb05de22f40b287d281bf073428585030a22144c287822b117e2afc11581cd0a26143c06f8293051a0abc55740df8d6a263c45f8ab10d0205a40b2816b04562aec28585030a22143c10987d103a20a6414b82610dd21b941b4836d032e0f7c22980df01fa123c248818914962b142a2810b03062cac23a891f13ee172c13a88310491084e6f081cd1ab222fc68a87450d861c7c06b8bad1a461d1c1a6874f0d6a263c558868102ca08ac7948abb0a16140c28885130a1e1d2c1468aab18a204344708213039a) (q (ReplayFast.packedGroup 6 0x15f42528421017a109c4ff8127004e22dc1c7831300ee0c5c168854f02d2153407c84dc86332ab455d8b73046a2aac6ac8ab11a2a314c0928a971756347c4f48d61072a3784663891b01ae2eb4691820b1aca0ef44368de90be62e8c3098747069a1d3c70187510ee22ae44668a2d1d82273425284c30982295429b8d2b1ce23ca430e8ed51df62abc52582bf0dc20a1438481090afa15cc3018b810c121fc45d7881d1dce3ba42eb84d109ee13e42a6879f0aaa202418c88ca831317d44cd871503112e0629b839100c60f5452d41899dbe38f43c78e4f03112dae3be8179102230f2525ccc7155a2abc66d820714952c96556829716492d765d78a330fe12d5e070832a89fb13f4555443b9cb6397421d844115892c96556803d17010956151825496130ac41474adf9aca0ef2282c03d0a092b5667b8baa925b0e6449649958bfa25f455586d1057212e21eac3d513292b1e0798062958319e44524abf9c262eba55ec03d0eb10d6e163835a954f2aac01b8499037d025655587dd012a07b40f58351125613c424c4a7d87060e3403f4a4b8dae15ea031c33700c528160f581da93fb1ae44da48a58f8e22921a9c7c706a5088672d8e5d0702110421d8220933f0e641974995815e10824a7c145025124e60be8624925f11c47744661904619822abce010ea215646f08e471bd2155c6fe8e5b1cba204c4b38e091c021d442ac8de11c8e37a42ab8dfd08862c2440948319c8e24041858e170ee62e8c5288e3f0f02394c41849218af63482465c8b70625231e56e8a0c918315ec37048bf948a399444cce5b1cba110c44c46298bca2aea2bac76d13e215d2291c6290a4522f65ab871491731c24301870d16161c52455cdeb1bf922664b3892091171b845aa48839c262ebc71d486592fa17f455586b50b151136359844c909f391c69c882d1aca0ef44368d351a961d7c7008d611c2e0e545d18de90ee237f44094831933e177a410c0050be920767238e410fcd20666b08394902f15ec6908d34901310ac40c89268ff700ec1cf836c8fef02cc04347e9987a2aac62888e10de11f9e72987790f222944539878113363b7c779871711591f7e7298a450ef21e44539840d08011e760a68ac48f1702cc315476b861e0bba3b4c33300c600d43b0c45306d11d4e13982af151611aa1b7c37115be0dba364c6c90c05039e07380af024d179e3c0899b102e177a23ec4c314b623d45ce447189ee13e4168429d925604b20e7c96d1581035671e8e4f151e073c732403195720f34555878b08fa11c424d80d5155a00c45c985e7154624ac15a829d03be294c49887d5006e05940578af305911c6e14e81da837f02a452940d180a603440df46ff8ca20c6a37ac22d0f651b162fd86448d2f1db44f889d68d231d5c2954687879a11ec070846a8cd702cc4b2465f8b5a1dac2c78165095918fe11587a9156118de5338a65158d188616686910d89186e38687148bcf0f3424d8b93154d17361e6847b0f5d160e47f80ca8a271f143e382cc8a0b11ec1b4450392ca2aaa083c5c1174d012608386bf0091096e6a0825b1a8501265588681020e1ad42878049155a144c55d85050a16140c2888aaf0ace2acc52b898f0d661ae435e8a8315560b342bf82e9106e0afc00088b1110608ac1948ad100a626ec40681bf026218fc5d04327864e1814723861b0ec116065648ab28adb18f439286a08a9722ac4414543879a11ec3c5449189ce138c2d68b9a88db03b441b411f879a11b2083c049155a041c4338ab0820f041c115849100922ab4558811f123a246455783450d02263c44c88cd0c760c6c32887ef0dde016c555813d01a6152a08fcaaf0092124455d8107155a08ac55886810a06142c5688827104214442878a2d0a7e15142a188cd0a0614442878049104e2084340898f155a28b44fe897d130e283c32183cd133a26a455585870f5e11ec3f789950c7a1e743f4811f1019150e4668681131e2aec4be8987141e0f34252899d13522aac5c9881d0f5e03b450a847b15161fbc10f814b0c76150c529454b857e04c22a1c57f016a1fea08fc5810cd9041e0248aad020e219c5584107955e2ac434088cd023e12444c78abb00922ab428585030a22144c287854514ae28842d689f702d61d5c0838ab90b46167c2a1854b123a2464174884d068a0c6c32887ef1556034c41b454b8d0209d433185c5036e2aac16988370c7a034c3f745438dde087c31f89c3055e29ea08fc11f155d146e1e68a7c823f01245568491119a1e344c78abb0a16140c28885130a1e14fc2a28ab9144227d42cd85ad0b46167c55886810f862dfc3d48a5715a227dc55582bd10061a9408f891905d2213418d87ef00b6034c27e411f8d022e7c3f583b3023e1eba27ec92b026113a6076882e8923143c2858ab31576124411483d7119a263c4be8aaf0bce2812248cab31576142c287822907ae2ae44668b67173d01260248ab8891f1afc359882f1555120e0208a7a889b233421fc9ab130510760cb86e887fb0ca42c643df931e1b921d1c85d100a202442a8aa9063d066e0cd819f05a50e4e12d82d08703110c16883479cb610fc72e432d9222120a188c587130d0c2e72d8e5d0886253c113425584aa032a173ca830513269c4c3419b8b82066c0c98289116223ca156c64d05130c7c31b82cc84c3) (ReplayFast.packedGroup 6 0x59a270c4e716021382016c0e900591ece4c4899d13090b861708aa28f3b0afc1484317957204e409d831709311d96633875382961e7239ccaa105991c86341869d05a51c6e540866a8d332ac434087390e761a1e54f8ab084bf2ab40d1825f10f119ae55d83cd16550d6e1ad8aaa82fb08a45a7817d0c89196630e8d2c8bdf3b9c774855d09f213dc2f74647871a1daa322c0e501d229540b28a9886ff0dfc55546298cd62aaa2c1c8af04aa277a1d1c8af0b050e4e01d8b7684af35046a18257072507be61e8cc7155a2aac62888e101dd06860d086f4806300c4558868103de217455d83a3079a2acc2dc8aad157214dc55d86bf131e08a40318b2a8bf70b1c0934451957608a42f28b2a874718cc0f7437f81660b1c4b2423b806a0db20f7cabb00622acc1148aad03de179459f8235155507be55d8031156608a42dc823b0da21acc5558ac901660ae446689cd094a049c0f78aae8477263c1af423990363b04764421f94e6266c40d419b84021c6a0afc1eb0521057624b83330d0d018e23284510a0a0da45a986e48063057c031862915760f345568ab90a6e2ac4340885d0f8628b44c786bf02ba16b45328a6700621afc4c7862915621a0442e8abb0f862ab45168b730f261e544218aaf0c8e14ac32c88cd141e261c55589a9133a0afc0cd82970a862e2439083b283372ab437486e50082065c1b2880d0192191445785fa80632e5c557887510e2068c32c88cd141228342d38a1b062226f453882a90d3e2b4417183a3046608c408588231006200447a80310d4a275c10f88af0335057603186bf131e2ab429b8ab10d0221743e18a2d0d3227dc11c816b0ea605ac35f898f0d0221745568b730f261e54592837b04761b943b2815d00820dfa3a9cb97155e201440081a3164a08ec3f5888f13820e9a390c23311e917ee2fd88f306eb016c1ba465995760f3429b849706660e3c2a485410a0a288459586e50982130c2d787d304c21d4c324c2930521191e55d83cd155a14dc55887c302d62c9437486e50082065c1b281d90c8e099c32c8b6716560dec54081c886ff19241b2415f8c66018e5568ab90a6e2aec0af85e5079a2ac434087b3093603b44c78063138226f44df8ba5155e068c15f81050fea2254115823304622b4424888f5104603e43d783b71516042c34f85ad09ae0dfc4fb837b0e4222a2031c063145a233450447f181c200f442581eb0eb11ece11a8aaa89a3068c55d85e5079a0e341c185490a8213441b78b2b013a1c262d78a8a8c2738244818e0a871f0ccc1c781af0839180652d8b6882bf23340318a2d02bd15f6114855a883b08cc118832914b610720b3c7d113ed057e4c78a0912fa231435c857e81eb068c01e8297140a270a031cf2915763784663891b01ae184c5d68d151a461d1c6ac834d0e9e2ac430e8e47155a3bec5b980f5045608a41198231162e34ac69c8d4f1aca0ef44368ab90a6e059c47a8505187a1a040bc8a971756347c4f48d61072a37a42f98e0317461d443b8857d00c6126c0768df5076e37f47188e3f1ca61de411a8c5302be2ebc3c88ec107c22abc525847d057e1b8444a870915a2180c41188250e1a18023b4c4e3166e1372300c0db0e2a3b5472380d50e7e101c200899b07d23b7c221878f156a3bcc2ef457d846a2aaa2aacee71dd227c427c890089a314dc1198391158e0ca4226ca5b0bb90e3e118823311ea0f3429b87690652296c3b541679bc235645588abb01ea08a468a8aad09a22dcc55c8063089a314c0928a971756347c4f48d61072a37a46fa8e711a562c5c7948e4702ce204455741679bfa3784663891b01ae184c5d68d151a461d1c1a6874f1562187469c8d4f1aca0ef44368e010ea2049454b8bab1a3e34d45878ba30ee23b545568efb187a3b040af8baf1c8218047298ee71dd21de43c889ef09f227c45288a730bea240420080ef148a1b8445e80d482bf331c556838f0aaa180c0af81670e1217d407786e08aab331c556838f1c26180c7048e0b0e1225343708a3b01dd036e7048e0b1212036a226c98f0899018e29b82310466132c03183d309821daa031c2310652295403144d19556263c226441d878a1daa1c7cde116050c66327839686273b7c203899a849b27943fc4189830a1b9207bc41d0dc903d65568abb01ea179411a8aab01da1fd415f8aae81eb08d45558aad157603d44088aae81eb2ab41898ab9046a2aac4c788cd12fa1b444e684a50a6e2dcc55d80f50b72265415c80b3105e27fc14c8293024e009c0848aaf0f6618ac0f783c5049a109c05e807b01ee0c6207acaad15620c4c55c8235119a2aac4c7897d0da23bec68a861d16e630f407a8df51d8237846ac8cc71236035c5d68d2318a6049454b8bab1a3e082c6b283bd10da39c47948abb0c261d1c1a6874f1daa391c69589e91ac20e546f485f31c062e8c3a887711bfa2abc66d8a4b040e219415f86e105320a4c14287090212180c3868a63175e390440e8e531dce3ba42bb87790f2227c44f78a3514a229cc0c4431985a20c5e0b4881e81eb263c4be86d1139a129429b8abb071a0e0c1b6836f155e21942a48a4105320a4c0e880f5103d0c4e5568b73157608d455583130bca03b414282bf155d0c4e11a8aab155a2aec51683190b7202cc15c8ab90a6e2cdc26084c3119a2d3c52a89cd0212))) (q (q (ReplayFast.packedGroup 6 0x1c5406a84070802266c76f878f0bbe3bcc7738ee913de27c427c85f506160fa41f68c5318a2171407682bf14c507065598d2b155e01245ca8d59155a1b0c525888b1df6336c5588d15040e331c36d8ad515ae20646f5891b01ae349469c882d15be22742f98e0300161d1c1f387510ee210720c4c189038227da3f9c02d17121d2a20ece711e522aec4888e4716e22e6c5578ab9083a1a0461e83a1155a14dc7608e711daa2acc30e8d59040e34ac663838d1bc22c143fd860916a6155440985ef10ca28ec1c48c530d661fca5cdcf291222391c6fa8dfd0aaa3784386441d95c62ab429b887901ea08cc265841c8aab3b0455c8ed5115224ac72987790f2215525cac04900612e4e070884a85d703b417547f1955a068c3f842eb857e0baa07acaad01e92b2e36881208d87049436182bf18a11c4e6298712957b2af455648c78fba2514565418996e20624174448b918e282220ec48b08392e2611882330996107256ec23301ca1fd2040c08115b923ee47d80c88a870cf42a14b87846608c419488f505dd08ee19b823a9703347c4f44b4f9c760eb455f455594a229cc4cd84011dbe29143c780d50bbe1c542aa8ef2911734ac4458ab293a7034c4e943e387c60ec25a4c85d172d2cfe194879c891f263c247809e96632ae4556816909c6026c0ee4b07931e10fa189c3e11c9e1e041894b038d0221745684b018b5a2c5257bc32916ad1d963b28c688cb32e2c32c828c95eb3994203479d81a61e72573c89d1c012b66733840695930a7c2d04ac7935a00224acc5b912b1274e36889d2887f1acc21f4ac18da229544e9c9d313051f7e49580d50fbd24e61948297052108b655985b9045a24e2418c7c3101a14aa415c68110ba27da1f5c6df07290f3e1e783ea8d8705e4361884b1879155e70087510ab2155c418882b17152ad64f4881894b30ccc52c479d852e068c3ce4aa1824a1b5a54fce17105d2a66056808891b7068c46d4a9786520eca189c5df1cca0c4c7794a818f862b9a51bcabf1152242438689b316a9222e5588d150c3a222a4f3c50f00610c5e18b8ab88fcf24ac3f349979caa39a24c4c16b09e121865838eee855b1aec08c82ac8e9b2adc24388608027005c0098a9882a704640a943e78e9a0f9a1a6c34d07cd1d3e3a6874e925f0d343a743e385ca0f8a1e7c2e5079d1dc65d1877092572e8c720482f974638fa1c2c3851759035e06b8bac877b359c1de45bd99f22eaa13eca810b7a2aca0bec17d105d09a613e826884b3096455b46018c022aea06fc0df157517362f285cc8eff1dfc55d491392262aea073c0e71555123e368848e90d72cc455d455b8ab62aea355c1190d551d86435876086f7247456041a18986068204bc675012d0bce1798af4835f05ac1bd416f82d605ba06ac0d510dd00b60d7802c8c072624301476994b6037a278c769157108fe11f81fc862f04e409d892b062e20e427884e0821b0434774404f809e05241a849178e1a1c5471e430986120bba020c38d095100c6020832d00610f6e1ed81a5867e0692481c76f0491232e4328ef2910300ec4404889922e180a082c2a3020906960d28b9c89e713cc27882d090cb24bc773481593ce3ba23e2c5b115451d864cb8642814f2aac52180a68c17233450443db87b6182a37ac7c310a9182e2568a5b034113465a4836c89530e0c5a48b048907352c5c5439590ca2b5a146c60b072904164a0844a81bf168c1e38b14814b2acc3b787c50d35010655d84a9155a2abc0d185e500820a5c070803d16ae12e412f8ab8808312a42f28aad155e068c02089c115722ac429b8681014a0adc11489030ace1bd4444809d051a2aac07880f311ea1f4414c84ad08a2042c241898f09d90296556804115621a0455c8537137e270425485e5155e068c0188ab3014a0104558803115662ab45578681012e15fc4df8ab9095228b454184d11195029655582bf01da162c1428895020a0a64115823104662b4424888f51046209407c8b9d095a263c5c980a50216152412780df15060964308c9a31029041e45a81068547119c3b04041895217945568aaf03460a8c15b82291206159c4868aab15621f44340898f08ce114c276804106d214dc55c42a395622ab45168031155e12a451b8ab90a6e17940d1810515661a0453f80df0c222aac15f858b050a225414c822b046208cc47a847d173a12442568af701f22e4c00085dd014a22dc2a480fd11ae0a8a308cab301be263c3408a7f0d661a54173876f0f8a18444478305057a1714531c8950dd128de25480ed046a2aaa51ac6b90d7a0b32448c18f059912a650280308547263c53f88b506ba268c4ef88f7046e224415184a905a61a344aa4a0f8b462882502c9a3146d1a2e345866693fb296c58a457b8af61b7a4f2c2b904521fd24cac6b91505262668a8916920717944814985827a04c2173c98f0d660b9a4b2c5371571240e1148b3e919722d45d343438686101a0efc1df15b20772191c323175522a670a8bae82bb17940ae4879955a0a5c0d58b888da71b4c54148658cb2352a40fcaaf19b6081c5c8481d91ea224a401caad0a6e0a5c2828b8911e91df63be8179114630f23f5cc690292319a273cf290a3238c42ab43dd87ba1c546348c6714763824705873112990f5625083d489c3138455c415382a627f20b3c1db128a) (ReplayFast.packedGroup 6 0x1b141ba403180622ab429b8ab88083246448e88a68063010401889770129035655582bf01cd025606a8a2d01de00c40208095155e2b8c0248ab3020a2ac2085c919123a0c7c2d341058d7e125c3e18333155a246448e8b71063e25442d38b4916a60af443a81a3166204141b640d59bea28b4077804900623ca47608aad155e081c6638095187a05e436d8ad5156634ac48d80d71a4a34e4416800b0e8e3bec4888919123a2dc435f8e47063e169c5588d150c3a1f0c3178b4912a2347c0f5819710ea336c52589e91046209440682271556314c0d18ed50dc20ef406d855d000a2e2c1f3889d0ec6380470b87710ee637845a98de9166237f455f892b1ca639a41f087810bbe3bcc76f899b080e035438a870d0d92319c51d810a8083057c51680ef012a1afc5568ab110ba1a04020415f945a03bc01889190092247418f89111c8e3ca404a86bf16e239c45568aaf040e331c61e81790db62b545598d2b1236035c6928d39105a002c3a38efb1bea23345c78ec10b4e2aac6298ab11a2a18743e1862f12a2347c0f5819719b6292c4f48823104a20342ae81a31daa1b841de80db000a2e2c1f3889d0ec60c2c3648b5318ce28ec598810b82920b4204aca7d145a03bc55d804900622ab44668df502be2abc55880950a0a069419c8b3e812b3b545168f291bc234ac663891b01ae002c559861d0e922ae468a8d231a72353c3a78aad007a3b0477d82071ce2244448c891d16e20c7c1ee8a1b0b4e1b6c4b68ad5171e048414b8d1f094a27a41de886d0346034c15f80370faa1d644988205149621943708557171638c4273848715922d2c085809484771544559415f806207bc5568505067200f45578abb15720a5c0d18b8302be200a0f7ca2d01de2aac5b886cd171d07ae5818ab082bf2ab414b8abd0466131c0af41c195562af415f80d303da04c207ac1eb06a103be55d80ef0bca0a3a077cab9155e03bc2a48541156203d43408c3d006224447238f2900923bec55d891f1ab22ab41038cc716d61b6c56a8ab31a56246c06b8d251a7220b456f8d151a3e27a440c889d0c3a002c3a383e703460e0c1c68a330ebe37841b785371bd208ec2f98b890ee2027459585af151639c40e083830a6e08ec5c4838d03460afc3f987f50fa21b4425441c1955631440f788e11116182466d838881df2ac407a868100622dc448e80491576247c5568aaf16d607040d18ab3119a14dc077897312f2169c504857f05aa0f54555865111da0c6c5468397116e0a8c36e8b870cbe1fd44fb81eb128903be6f088cd187a2dc45568207198e1b6c56a8d591ce2141c6fa8f2912223bec07743d585aa03b415f88950fea1b945c3817107a903be6298aab156634ac663891b01ae349469c882d15be2ac468a8d1f13d2206444e800b0e8e0f9c70087511a6a2c3c3b88de91bfa391c30e8ed5155a3b042aa870d111603bc6348c6714761cdc0a487310bde2c2c42740f5955e07040188049123a107455688a3155626ac466853701ea00f412f884b0da2048220ec8cd155a228c55581a312f22d5c5c98a0904be15fc01f86fe806f006c00c801d006d100670b877087ab22dc47643918fd20e3e5aa861d15610e265c8838911521f7a185cdeb0be637f43b8830b0fcd00c6024803085d72ac437882ea8383070455d85e5051e0702185c7cb11510a3e6ac8ab3156218746958cc71236035c68a8d231a72353c56f8aad155e081c66d8ce315aa347c4f48819113a2aec5b58a4b111637ac2f9800b0e920f9c70187510ee22abc2878efb15662ac44f38b711222391c55d8f29071e0e842a08aad157214dc6ac861d1a56331c48d80d71a2a348c69c8d4f15be081c66d8ce315aa347c4f48819113a2c5c2e7891f021223341c883dd1496222c6f585f306162afc1478c3d0a0e2aac629802d069e1d942cd85af07aa134a185c3911d822ae476a8e711c8e2abc5598aad12561f9c7298ee71dd21de43c889f109f22944539830b1336206c7648a451cca393c71d8e31127624f42838aab005a10042b983d488032ae429b8647074e05ac0b289f714aa1002147caad03460a5c4088abd155607ac4d58acb051d0f561ea8a5a88031f442c5438f9ab22acc558861d1a56331c48d80d71a2a348c69c8d4f15be2ab41038cdb19c62b5468f89e910322274005874907ce37d44668e010ea20f74525888b0dc237ac2f98dfd0ee23b0455c8ed51ce235641c78e091c1624241d788ff1bc217bc51b87e6871f2afc7608ab91daa39c46ac8aad040e331c49587e71ca63b9c77487790f2227bc27b89f109f22944539830b1336206c7648a4501aa399438a8e4f1c7638c41c78c3d0bea141c38943dd824a141c629438f8b462ab414b8859090e006404983fa85d718745aa41c1972a07044bc8d59155a2abc1038cc70d861b6c56a8ab31a56246c06b8d251a7220b456f8a4b15ae206444e888b1bd617cc005874707ce380c3a8877119b63ca455d89111c8e2dc40248ab91d8214dc3f882eb066615242a08abb155a068c1c1838f06de0274384866a85d72ac43408c3d155a14dc76a861d1a2a3bec0d18d59040e331c6fa8dfd1bc21c34454892b1ca61de43c883e108023824705890911fe0ebc40685ef0f02177c7798edf1336101c06a83dd18a203b415f8add05d6225423e8ad088031a0461e8ed51ab2)) (q (ReplayFast.packedGroup 6 0x134435888b711fe28b406584910bb22804273418592de1b3c0c2896f0506263c13c86cf07ae2a1c2fe88d711aa0a3413c828307ae2a1c4c786cf0e0218bc558428d956221743128b2910aa1bdc3528a22830b2acc558898f10ba2544273837b030a1e4c32f411f92de0a0c13c86cf155a218c558830b023e0a344c786250e020f5c4c0411f86160a0c13c8abb023d0c2e55686cf15622dfc559428d8f1a218c5cb8ab10f9a263c5a489510f9e18ec32f41c18c3e34543708179061607045588b8b051a096c4d9800502c50f561ea8ab092e70bd4579496f81c2034c55587e7919a1f9a4aac8d7063524fe08c811d1192268c476493d956e168c450493386060e4a498c2bf0376034c14d829090b337f455f88591c151a3612d868c91d32abc3db81fa885b0eec25b842c91cb296c16483c50ed70be43b541b383660d04449468d8c3a26cc559800316820b42330c7570cc1165655d827d14fe16541148ab28c971a344ae895481bb0374019864a83f72abc0fd8ae303f922b63c682f6914f26f446a8a1291472aec2db8abb0bb608a42ca416184522ac468a8b80814708c40b0408d95760ca429a4089811a028c0444891809a04c2445c53f0a8a2b1225fc2c9097e05820f1c1ff02d2078a444c3c3156d193639982f70a4e2ae231cc6390c9a0c6a303c4731341107655582bd056e1074303487b945a282242ccabf146e23fc704484f948a212e2af8e6490632aac2dc80b3058e02f4094806b05a120b6396810c90072adc35f898f10ba1a04401862e862f2d4c37641df8b5e0c5a04dcaad02d207fc0ef40838136020c26e482b8fa22174143479989360eda1c2c38519da035c48d8cc7198a2c4467745fb955e2ab40d48798877f2adc1df89328a732ae429c8a1c86cb2d4c1b243e58bf62ac2146c39505190b9e48882e6872b0f941ca464b8022192a374c3e50dd10ab64188ab0820f054415640138232041a007c00f0025205607089d2902721d4540454d945a1532066c093019917c62f88aac83f30af40fc41f1845207c23c5c78b1555200e07b8b6e83af075c55645eb84fa17aa3fdc5270089071e0e388908fe72abc15f85f8856b2aac24e80591281041e5168106827f0ad409f82da8fe300e41b347e78d9a26ac09047df945a287c30542f785ee28323e5c08f13611de61948a55106d1d8e53b82c88eb721d45188ac68eb3149c5a1471595760f34228443f91b210fa389c92914091c2651686ff919a2a72210c01700220f142dc84208deb129424d897e87270e7c1c94425916e22d421245ab956e12142d5830307f11bc6555813b092a04b2374c39510311b767338a448d8b2ae41818ace804b00ac0128128819f2aac06782c900a604c226cc0f709b1134603f84d0810b021425b45f1834e17c2361caff15711a5655c81650639170e57e85c28cef2aac55980b3058e024449f42f796f2282a03bc2f709961daa03ac7d1052e1b92034c07500d2109a035c07700d6109a32fca831669162614b85888cb30b24265864b921e29b2323cab712de0fca313cd1f106634ec416412f8c4e04bc03b807107e5189e034806f07e51896340898f0dd110d64d188cd116a23b2039c07b00e60fca066c435015204d406645f18a521f521cac1790e3e338c56a8d210be20e54558419b83362ab2310c71711590ef63e78626820b04141de45fb8bfe19620dfcaab026a06fa2f9cd2d111104360868ee6842b2aac05685fa83bf077c55640f583da03d20b1cced19de2abc10a816283f302d4387812681232acc0bd86248107020c04881f8879702cc05e40478fba0f2c02345df896e256a2d4c427094a23b22b9caad096e1edc59d4555866a15522abc6cd09cd155655d8554851324441444555957206ec25d85470bc6149c28f45518116020c2784505959a137a279c2bf152d139e43a86f489531b345bf447d8b8a28fa22fc5590ee50c9633b8a3e85970b2c192441d8d2a2aca203c757106105de4318a9082c70834168401382c605dc00943eb942e28521eec9ab119204821eac7cd14e90e5e22f86208137022c04d81f885472aac02c82c705450e2647488e502bd0e0e32582cc862f16d456241e18b6a0782058c0b112bd0c2e36d887b0b790a8e55584a10c51089e40a8ee683df125c23541c19a2a347c1f58ab0832f20ac558410594962b5a077cdf50ec61d6c7048e0b1212380447f886d0b52018e6a583bc806323340188ab0808331a46338149044d00c6556818b006201045568a2d01de041442e868116e225e4031418b8a6e2ae2020ca2d01de2abc0cb85471436041448c891d16e2010450f82e915720c7c4bf8aad071a0e0c475818b0635065e0188abb0bca3784663891b01ae002c5568aaf040e070461e81790db62b546928747156634ac69c882d0e9e2ae429b8ec1145a03bc55d81050062143c7948efb1bea0424738891116e2042c35f8e470a0e2aac6298ab11a2a18743e1885d0d0218bc4a88d1f03d6124476a8cdb14962d4c0cb89e9104620940d1826d0b9e03e437083bd01b615740ed8b8b10da1d8c1858203044e1b220e0caad157214dc01881c108ca14120e0caaf15762ab455c8537006204145b8850f145a03bc020810b0212287c0f781a30b9e2af45c78205062e0702147c9c11411089e51d84f30ec9057e4ef8b5913b504164f38030812b) (ReplayFast.packedGroup 6 0x1ec421c843d1545046608c88c9173107de35b886303ed20ce3708832947b1b5c4604a0b85d218ca1abc05906ad23ee47d880c933f0bfc4cf4927969614144934125824a16f466d8aa08efb19f44908a3d19891d163a2877c92271b7c3708747084e244a4ebc6df0dc21d1c419891285db1aac176482f9c3220ba495ce1912551dc670c8770913b385c4954751913a1d424b4c89d1c0521b64368750903321b4701471f9a9a20621c2c3851a45002e1c2800a81af035c69146e181ae349236fc0d70015187e30f86de8db7187c370467d8c3e34820bcc1790db50e560bc871e824b049436d43638f8619f2033c39500cd0d861b08362844b0034112496182ae275a03bc01500ed0ece19a83b29007200c55848e5899623921f2c39507c923463e98ac0896322bc25841d982d607623b5c3310ed5028e26180a2883b0afc20e40dd866e0372083c11d020d14ee242853a80270474009400f836a003a2ffc15b12c1150e0d0845c844317842a1410599b60e141918d2504422acc69584270bfe04141f3477d8e8e23421a6c77d1ab20884692834d15be3454313491395be0d32468ca0b069910ee468843a8e0300cc0dc833f15d91aae092871e8bff04944098c52887719443554427956634ac30e842687730f144894185904a0612110c00b1a4a1d1a0f1c53703c5086e1dc87008433088410c821b087501ae55580a900d604a2014c02905a10e3e2ff838e920b2aac24e861689cb0224168436388960d8c28240c181821392476c321163117ce55c8ab706060f0c2e1438f871e17ca30bcaab00b2085225fca3b0fd6185c2fa4431956e10c44b441ad8eba2a3a00fc1ad097d007600f801c86b72aac02c835a8ca7236419e89828bbf2adc1dd85de807f00fc01e865287fb0ff455d484b9c662adc3ae884a90af1f0c42b8904832b06544764a4b95661f0c43a8682947b081c55740b796ba2afa025cabb079a178434f40298052012c05b4a29955602a40358a52928f00ac4a348a994522aea386c6d10d7e0a12246cabf11521d0c386429f891a0a7c5354a3795fa02641f84659859200d432c4a3394fe2c8a518c447088a2a8a3bec0d7070a246c38f8cd90efa331250ec33d0bc2147a509ca0103dd254619a81bb0765225e35f89508dd7225c375473198d2319c51d87311615283e555849b025925860b68ada885b396c4b08e5c844b089454c413f891211cc5c7401d803a0c34216407380e604fa2ddcab700920c1c2dd4a0b8c4e2b7a367caaf03461b3a324c6bf07bd17f60a881190bf90ac61588648887f0cf421f4a07894a26ac2814a01823e2ae24f4c54903c1279e3678aae83b7076c55645a182fe23a229dc2990b9e14ec2d049db9576163c4e084bb10f51f2e1bd898f0cbd1d7e1dd82c906521f2a3a8c7510ebe1d0c70049d982d6175434249d7935622c446488ec88431284059830f08411b5e0bc86d68227044c09841619ab2058440c49d39222281a4d9cce315a9133e77384cf1571268655b812312b50c964c786b906491fde3fb8ab292f30cec17749778072248a4b7c8771079236e11488da838307046f4495d93b22de44eb4929931e027a303c4cb0c0e1f02213cd391a9d01ee26e898112522a0a036c06d00f6109a482c87110a906c65568203007606c2423c98f10431a0437747e3823e2ae20cbc16b032d1f5e090898f11ae0ba44c04581956616e42c04069956e12dc16880690c8d1c0618787d68d9f05ec0ff81fa83b700ec10181da8d63047c55c468b90c61a2a0cac19511ed1a2e3c68b968cfb27e418f8b488c1b0c8434241858cfa06122fec31f04f113764bf8b7512f909fe4d382731405019e68a83e480432adc1818b370042019c0bbc06107e1047e08f81771576270442384bb04f328b4305417782ee03cc08f80f114b62aea0bbc11f02ee2aac07480e514b62aea135c16909b905de08f828304fe09e41358abb09822cdc26184c70fce2adc2ad83bb060621cc559859310ea16bc2da8177155a2ac442e8aaf095e191c1fc8321091211fc2768aa316a61f720bbc78d02ed02e605c8023059112be55685370bfa2ab2185cab7096e191a08fc4af155603b4069811f11b20a0c13f82790d9e09ac558830b0c1a2ada185c85d131e054c340897d12a2247c48c8b530b1e16b43f1830a8c1b0a0c13c84e68bfb1f543db84b700761f72257c11f11b20a0c13c86cf0bfa26ac55d87e7095d17f6233811e8bbb2aac0268b6489cf283c55d44af956e28bc257411f823e2adc27385a31575139e2738aba8a8f28ec3dd882102c5139e08f8ab707760a0c13c858e89a3121c01e87ac87ab0c8451e43b38a4e151c28f421d862e08720eccb530f4a0762146c3030c1909ce33a86c6823f2ac413c827f157609cc135811f15560ecc141828d156625bc4c786cf10ba1a044a887c316a60d7c5108919123a16b4185c64102d6213456181d886130f5417442f58a4e012428f428d84f209fc55d827304d6047c55583b305060f5c31941c985ea0c220c2c72312ba1a2a08fc11f030a0a0c13c8b66823f0614141827915661c6c559896f023e0a0c558885d0d0209fc13c826b0392059451085ad13ee263c18541c9956621d44b78abb023e061455887c310ba1a040e480f101e61b3c14687d2861713b43d38904851b0f343e1868110ba14dc47285dd05f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec43a87110c5e2acc55d88cd027901ae4668abb155601ac35f8045131e031415e805b0dea05a40c0833f0672039c23382c902620b64089817100ca0dd41748657130e0b1447383650f4228320c0caab00d61afc022898f018a0af402d8153173e246418f82f700ca225c08982fc82d305a42f28aab0f5d05a6022898f15561afc035885d057a016c5168a1b136a2ae40b8811f112e2614423413d931e1afc4bf820e80cb05c43d580648227263c35f885d027a225a035c045131e1afc03586fb10ea1c443178ab3157623344c786bf12fe083a062c19303222082035c8cd15562aec035833d0bc21eba035c0451576263c55586bf0dea217434080bf00b6048403581090f622ae429684bb05fe248c062849080d701140a986bf131e25f40908abb1556069c42e8681057a016c25a81fd145a05fc471806b06760d04284850d0f922acc59f83fd065219245498a2102e207142d6864080d71afc022812100b60af447181a7096a28b44c7897d1232054c26e8abb15561bd4296885d0d0202fc0358ab31376142c55c85e3017e2a9408f893907fa192413e817101f9042655582bd0152140c30c8a430c4902fe01e8b530c9101ae555862d10621b0421e4045956e01141dd8aba808b2adc022847300d502e64068805100225bc4f1895c80d723340228ab7090a2c7c23f80b90f6e080410281ff0406122435f82bd10ba016c26e897f094a1c445558abb03be20c4215806b0d462acc3d88a2d017e062c55b8ab9169613c42d189c102d60c2c2cb860c81ff064403240f981fe044a05cc045156e0af402d80b9034612d40fe80f9057a016c05c81a30a1e12d207ccabb163e2ae40848a2d08e6122435f805b027e23345c688eb01f21afc55588cd0dea0af40598127023d03e607c85a71085040626186c281f32ae429b85510b462d2c36180f902d2060205ccabb0d7e01142448ab708e62c7c55c85370202016c15e81a3096a28b40fe8551027e23345c684dd094a23ac0c38aab0b4614dc2ad8b15034202cc418843d045e049c05c8b1c830f061c2d38842830f2ae429b85510b462d2c361869f01f206042da8169830e153c2a64101956e2ae42d18537057a016c0d381f5063a12ec25a817f02d22d2c466886b156621d4555856504fa14445c686f511c6257427b811f025e04042a941db928a1a120d4c05b0df62aac37a81490879011655b80450f6e2aec04a8ab8833f129c28f4095956e0c0c2d183f8808b011404a8abb145a068c5a98ab7157214dc18185a307f2067c3d58a6111b222b20cfc7dd0ae6210c133819f04da29c20cfca111412236429e4095812a2aea08dc293168d025602d8ab90117178c55b83030b4612ec08f856507f206cc20283030bc625e40464065812a0d92022cabb156e01140ed85a31571011655b80450b462ae2022c2bd00b601140d481fd0f1a063c45e823d156e1afc42e8ab90a6e0c0c1f883f30642021408d86e50dda262c0c986fb033e2aac1ba865709561cf40a48573096e074404584f0808b019455b82bd00b6068c0fe8a2d12ca2ae42d18ab70d7e0af402d8ab90606047c1f983f502d212dc01d804516ee236424f85a70262164440987e087eb2ae4278848b011623643ec42fd81a604c20edcab70f6e1afc15e885d00b60fd41fc874d06420bf437687b10df6290c09887e2810b076c04246958452156a032c52d156e1afc15e885d15720c0c2d183f109760fcc3ed869515fa1b1419085c3124e129c01d8061011e019402f8b770dda1bec22448bd90862aec45e8ab9138212ec13c48bd9576217445e43f1956e0c0c2d183f0917b2adc55c85370606168c1d388ed07e1218e05a88448ddf23645168a08884721dc43886368383314c6f08a9f105e1cc40e040878452021a05dc2fd096e0d9c05d84228d771aec431863b0ddd07de08e815103ed22e61e1847314b1096e30d8b4104b62c4a061ce5b1cba110c061896712c622e239ac68d117900a64a08028827b04f4423472d8e5a157439a810c8c5334d4518421f9556126c31441ad9d8206b43ae8a451cd63b2410f4435916206521f9c3f912b60fcc190848910ba1b9204dcaad0a52026a1e5ca2d086902f625289ab1346254c05e41cf8fce073c0908aab094a0f2a56dc63905a52b5e51d816292f72364252845912f5113e46c8797089e25f2566c20300a201e2184c309100516762d7859d0b212b2e2138d170c4d29065008a40903337a440c482190ba2082214c5a316290ece25d83b28847108c597842895932aac15f8ae0958f12ec3564ac38bca29aa560c6d711822d546fa861b0e622e422f9cab9156e168c23985f28c1337ac304484b923e16320d6c1ad10952af63cb8473130528ae5158008954710043a1877095332a84460482f953e20bc3a1c7431bf92a5e06e82c895232aac059802687ab2d4c18b83d50dd52a3e46b8a8c9187230c1b6439987320bfc1b642878fa2216c1434a87957616e438a4a8184522d8253ec5e30976147a53bc229157529d60b58ab90b462d6a448caab026e2242536c5c1153905e60bc85bd19b61b5a535c0ed057e0a12518cd1515622c3438f861d1a5a230248bca310f6122e634688b88b6f245c72745b18b6216dc4614a63955e016415f81f2922b2aac62888e10db108e648a82389287230445d86da887b2aac16389428873) (q (ReplayFast.packedGroup 6 0x2d24084817110ba2a0c18f800103b628b406a81930322193c21a8aab12d6069459f86e681ab00a4012808b15760f0c23981090f862d240c7831f03b615fc51688b102be2a0c10f81710002068c02d823d067e11641948ab91576179438d860101aa0954390423d8bca1f0c02d87af155609543f187211572224c194871a843f2a1c55c41db8bca11cc1e18333142505c604587c300521a2c55641298d0202fa045cab31576009411485e516ce2ae2015c23d156d009655d8025005200ac46f81290f862d240c7808a8253009401589ab1556237c252802900b62acc21e811302e2022e35f8109136900ae01286bf131e2e32012c029004a00ac55987c30d7e016c466868b011612244bf88eb03b62ae2045caad156e0eec0458ab88057009455b8ab91501009655d802902121afc02d88cd004a1f5c09489b5094a2aac0b88ab90226047c2a94025804a087c55c86bf156e16e4114802b155a068c4fa85a3060606a407c83f3095e09b4595421f9572076e51688cd0d7e00a45598b7d155a062c3e18b49037a2adc4fa885d0b46087c5a28b8f027e1d6c4c9860f012a175419087b70476076c379813c843f047c55b830300522acc3e18b49037a1afc5be805b155603e415f83f3095e032413682670b2506a655681a3156e1afc4fa813f012a2cac13684ae8087233451685a716bd00ae4668a2d0f1a169c28c8ab8804b1afc4758b8d09122adc01289f50052016c0158ab30f862df45a481bd157202540218263095d031655b8095126612da021cab7155a14ec04a842f086612bc136829313d22892015cab7005203140588ab8804b2adc35f89f5119a28b4014810900b6268c45a8713140a137450189251572122416a818f0ca20d8c2d18303045e02542d3864d09162aac55986b10a322c5428285c3124e0afc140802511ee0ebc1b3802b008608fc2b441298d7e1f5c4c786fd0e16208435281710cbd01de1dd8017098201da058c229155a068c50085a3034216e41dd8b2b09a609b426084af01621962062c5b9156e042435f87a90c7e1e343e78a831572031435641098f9a1e4c5a440298052011455d87c3156621043e787cd0456042409485e116ce2ae2094c05b0c660f744c788c905d22aac4bf81710166044c30c4109808a1f0c0148ab304562adc5b08ab8818f2adc2d18180805301143e18ab3157600a42dc8841107e1f3c3e6822b057a217402d8ab9018e0f342e08a2d02122822063cab9008a1f0c5598abb0b72210441f87cf0f9a08ac42e805b1506146c51680c704f104264e0857f16be05c43288ab71556087c0598091093604a435040c78b4e26f42bf8b5f02e2194455b884715561f5c4c781cf0122129408481a905a100a602287cf107e1f342e08a2d141215fc32889c10f862acc420822b00b60c7415e8ab3145a0bdc3998a0913820cb455c8abb156e17cc1e185a316d211cc1818b4b08ae118c04a822f0a0a031c1a88029124e00ac1b3431d95720d545af8ab6804b2aac225838d07160cc41b3807d059202b40124317955618c448282c885fb07d41fc42c5922e0fe215dcabf12550aae5a983f285072aec2d189fc84f70cf437742438f1a0faa11ec473060608bc04a8a9b13e60dba117c3030b462bf2107c3f100be049a0facab90a6e2adc2d1830307262bf4493408f956e121c04783f081cf37a407341c5945a29b20d3ce091c16184c48488ff120e108c54a4187957212ec293833d0be5060655b8303012a1d643fd8afd13e505ce490862882d324842bd413d807a0c5a094c5dd106103fe55580a9148604a207cc17101fd039e4b4882e808b233402240b99a2a2302022c045157501c65138a171419011605c8ab7008a2ab402d878d00e217942f1828304f62ae40738875156628b42d38b5e81cf1e3417b8a19142e2adc18185a307761afc15e885d145a169c2458b5f0a3205ac55980c910e20254323848906422e3432086850556161a038c04501722adc15e805b01ce011455686bf01722adc03888750a5e2acc2d98ab880e32ae415e80450172047c02d8131156e0c0c2d184bb07762d6c36285650a6a0324119823100e205ba073cab90b46039c43a8ab30d29039e08f8aad0f1a0bdc3998131156e0c0c2d183bb145a276c13c85a7091608cc118824f0a0a05bc064807081330c842a08753147d01c6323895b02e601c4050809881930ffc204812681731afc05c88750e222acc0908a87157102e655d8ab9057a011455680b90d7e263c55586f500b6047c09881f91552044c0b8878d0afe09e2062ca2d0b4d02e655c885d0d7e178c0dd851b131e2aac37a805b0976149c08f813110a2044c5598171174a295c4da8221067a1ebc50e862508de11e40a5888a80d728b450d4065800a0ab2022c8cd008a1afc28d8aba808b01144c786bf00d6019437d87110c5e233423d898f0d7e25fa032c8cd10ba0114340805b057a01ac07c864902e21afc4c780c506ea195c16283650f42197444380650c4a090c0648abb10ba0114340805b057a01ac07c864902e21afc4c780c506ea195c16283650f4e1e8c03280b90c4903263b08a0d0576289c35387e30d3204c205ccaab131e1afc3b086f51572178c34082bd10ba12ec08f885102622acc39d86410a560ab443b80c9084617ac4008a270cda223c4e580b880d7011435f898f00d6) (ReplayFast.packedGroup 6 0x391c3bb87731ca6157c71880e6812322743a1892a80d7077c4af4047808e2ae2034c9470fb9011e0238ab71556010c2508059140221140578aad00d22aec016807714b60ca427340699576011c55b85a307762aac02184a100b2280442280af155a068c13686bf00d2102401688e506060fcc5a98b82808f2ae442e8aab0086128402c8a01108a02bc15f8aad0346290455d86bf02262d4c02389e9005a14dc4728a5b10f208c40b28625056228840ee814d040a20e2023caab00861284520811316a601645008845015e2ab40d18abb04da00b411f404598d21cdc6334043808a011c08d8047008a03bc55580d3008a02cc023878d10b628b455d8229056e16e455c8715119a22b430587df008602ec0358071137a2adc09084a513522674503862b00b602443e1883d16fa203c352857f06361e9429540ef8f1a2aec11485b901de2ae42f288cd0fbe010c0358107156d046e3c68abb045216e455c87150fce010c55b4047808a2aec11485b915721c5401280470fce06a2023cabb0b7208a438a89f5165609b4466806b155a068c5168aab0166046c0c58aab0d7e233408f8aad0346263c4da87d70dea1e5454680bd15d228a429b8046831712bc55b40ef957627d45958ab8812316e43f3812115561294059822d01220dfc12383c5009a01b40e782d0818734b46fa8e4702e623046f488591bfa24ac7298790810737846fa8e5b1cba0d1c06189631c121cd2022cab9008a020c077878d1566062c08f8abb0bca23342d183cd0f320ce419f832913b5062e2548aaa81df2adc5598083004a1afc3408a570f1a216c51687c3119a2d244c7885700e202ec43b86870586267418888f105d20a9c35d40bb8f1a286417b408395722acc02280ef01062aec2f2811f119a168c0128aad03460f34516853b0a6e0c0c146842f095e098c149826714e22cac5b483ff03be130c1db88f50bfa0b5c03582cd116225840af810b09de09aa041cab901de01145568ab3060600c40d383031576179408f818b08e6168c340885d03460f3424d82bf034a1ebc05f85f9067208dc0418b770652180405780bb0891069e5598237155503be68a8cc71236217455d80450bca1afc55983230dc2109c695861d0dbe1d2468f8d3500c60f9c66d8ec115722adc3408e31155a081c6fa8f291df6391c4c782371556314c1b18aa1187a189407b88c109061d441a885591ca61ddc76a81970bde22640d380b701de2afc6fe8de11bd1069e7238e3b0f220c4a0cbcaab009a052410a416d98d2319c3f587371131019639882ea808b28b455987c315762334035806510b61e3425488ad0fbe169c038885710aa2ae43998a19057a21dc08f8045077614642d18303074e14140b5816d090e22442ef83fb02420c844ce868682db041c08580950c8e12241908b8d0b0e209c3424045919a28b40328a9d137a22b450c885b0f1a1f7c55987c310aa01c40358ab702422674211896f008a1a040a989b50ffe21344aa410b955612dc02680c8820f1a044c781f713690196032855f198e246c5568207119a28b4559861d1a563ca455d8efb0316336c19186e1084e2ae47608ed5020e2e7c49d810b032e0e9a083c105187a345436b8e3312361b7c3a48e711bea391c68f8d3500c60f9c46084830ea20d442ac8e530ee639a45288a73133608e476f8a450f1e21bc3108ef31dce3ba44f884f912022afc6fe8de11bd1041655681a3052e0c72077cc5306c90196663891b156e1f9c62981250dc2109c5558e31155a081c466806b1ce22acc3e18d2b1e523bec0c58ab910ba1afc3408025131e26d466d86f50f2a25540838aa105ee2d240828de1124234d4077855902da047c55681a3052e078c55381d900c905b661e8de11bea246c62981250dc2109c559861d1a562a844908d3500c62ccc7608aab0f86391c68a81a70382230472984830eee37a45288dfd157e38ec3c88e4f035a29cc30d899b0d92206c3f588bf1d91056e42d815b02da101a11bc87510261e5411b413381ba2adc24383bb11ca003c49e411b884a16a2042c72b026501a615f84a1156e2ab429b830300d215242a0836b155a23a408d808486d710ac1f9838706f20daa034c4a1156e1fcc53184b7133201a21b5cb5306d50d9639886c8816f37ac6fe80b686c70a5c0d187010b9a0ce427941e3852e00f40f14045808a2d221aecd430bfe35020acc15902b6036a1aac01900362c4a1a8cde101cd090612081628327064c0fc8304863b2adc1dd8487007a14dc04a80370ae509567388a731e52179a11fcb8311c908f601e8487060613445938b7681f303e469a423782120ba411a421f955a33143dd8a98842b2aac15f811f0261076e5a987dc83272acc53f869c83233b9c2678865099a2bf20b9cd2d02e505c645a8a2d13be08dc1ae40f98cfa22ec49040d589760bd2045c1a1042a0b22012c02500b61afc04580d5156e03e41a9837b1556126c0b840f981aa2adc0458abb01f200920b8caab01da218a07cc6810f861afc014885d16921a2c18f85e5155a000448c8235155603e40d28b3f07bd035601280d51576179416b817106720cfc1948601157105c601480250d7e022c3e1847302e2035455d83c30bca064410f88cd145a1ebc555868f0a3a15e41d18ab906060dba0c8c333142503560128abb01161afc01485e50f86))) (q (q (ReplayFast.packedGroup 6 0x60a10acec1042a221438b8183079e15ac11cced50f0908de7648214845f378443642258c0a399c1a542239cca0fa2110c7671de1086e4cd8782842b266c77041f99caa39aa0fbce530eed07ce7298e6a83d71b7c3a441e38dbe1d1a0eecf290e310766794871c83073ca40c1400b88220e1448d8ce30dae16f468f820b15be2ccc54f8e531cd229cc4cd8edf1a6a2c346f48dfd157e38ec7278e65148a3b2476e8ef50bd2148c00587470e9e21b42ac877314a21e142b583b105ca3d4a0e7ca25155d01ae0358ab2801b003440e41c18d7a2a3a0d6c1a303c506ae1178ab6801321dc0044087810e2aca08ec3bb0b39046608e811883530394112415582aa25820adc15b1561069e0c9861e832f0cc410d40a38356028a06ec00d01b9064e0bc867c831706542c182d282270d54089413b956629fc0c9413985da2b5209bc5590ee904b651688f68237249c04a410b808600941e54109955a14dc1cc811a8203040455c4107905a1cbc396406995760f0c214404380d2010c55d84bb1571040e4778b6d11e503d602981b28137048c04d40e395721414450409b88fe0252046c0af06ad01a60348abb0086178c11188cd0d7e146a034cab3011a12a403480431576178c55c811f03762aac15f809b156e146427385a3077616bc2da8267046208cc21880ab027204ec24c85210a0a0bec194805303e614fc44584810cd102ae55b80cf05f6256c1ff840914a5026e55c8ab300d2023405580431576178c2aa8a2d0136056c08f8aab057e224442d88cd0f861e3452b80f5155603442aa8ab9023e0afc4488abb0bc623340dd8267046208cc19483c5094e2bc4000897305f225e45d2853f0a8a038c03f88b7024212940df82d1159e16b42cf831509fa253457c40f5944216b418a81030daa287c4b682e904862854357824b0f66152c50c830705a610d425289a9037e20f423880f482072aac55d85e3157228842d683150376047c15f8291052a166c49880d11122233409084a5037e040c00783c5018216342538af10592222c17c897908321bc2081c2d1000a0b4c31c8a0a81eb262429540c1955626c40578103025902ae55c85270085026e0218aab04422aea046c06915762ae4082808d046e2aca046cabb155a01a402185e315561e741198ab904621afc14b81bb0136233408f898f0dea2a9c25382ff05e901a655c88cd00d22acc04686bf10ba2acc3e180431576178c0dd86810c9202ac46689f516a616b453c82310466129c17a810914ae0be4555810715da0ca2046c4a915562aec55c80430bc62adc273823304e208c413385190b6a16bc1dd85a310ba1afc3e1811f037602342538042811b149c53e853f060629d436288730b86042c09b879708fe191c1908a3f0d0a1d4c414888b01ea0b6a034c0c1156e010c55c8abb0bc6139c118823304ce17c41dd86bf00d2129c021406980d204fc06340699576010c0dd8aad0a5229f42f18ab709ce099c2f882710a320eec2d188cd0d7e217408f8aab021604dc0348941015207b41ea87dc80d301a4180897307e602345a98aea826f2adc1dd86f50f2e031a034caad05a21ec403440c180862ab455c8ab30d7e14a442e8681131e03dc060885d0d0219245a98043155a1afc4c78625119a14a40dd8109155a047c5558197057e1bd4054811b967a0b42060c68110ba1f0c00282ad152a20340b585ad018207aa054caab0152050c096411382b217ba058c4a3059502ae42e898f0d0207dc3208a75061101f6398860280ef1774168404786ae2aaa021cabb00ee010c023807d1566046c151409981ba239203ecab902ba28043c687c314ae12a45558ac900b2128415f81370a0602d405780dd0266296c47286a5001e2a0c24c80bb115a001417f8733142e28b450489bd143e1e1c0908877133a2ac43e1878d156220f442d8ad10a5619e433f875715b6297203bc0431402011c03b8ab302360d6a03bc6bf1576233428d878d10262aac50086bf16fa0af455d8ab914ae01f43c688131556280435f8b7d094201640fc88771592295c3e1885b15760f342f2807706661ebc55b87970c4a1a0435281f7150615fc05d86a90d3101f62508059128223340838ab70606168c17b8733159202ac55c8ab706062aec2d18aab06ae02bc02c8ac9066e132c3bf8a5b0b5e16d406483a70b560fe4323807d0f2e0262055cb1d0156270413c40ab8b860d8449382ab06d9018e3dd87bf0481011e55d804300c62adc02380b1157101de2f2814c80db391c08940639572018c55d80470b721c543f3406b815601b412240638086011c1ad8a00808f2ae455680630086011c11e8ab6808f01ac3f3804680d7018c021815d1575018e02386cd155a292c5598cc712361b7c30e8d2b0e92081c55d8efb1c8e30f40848179156e38cc66d86e10abe0eec36b84271daa248469a806307ce01ac03b8e710316120c3a88de10ab2039c3b98e531cd229cc206813f045e2b4c760825483172ab41038d15118101de035804702122adc0218a01029901ae0238109156e2aec2d183bb0d9a2ab40d180431402173c1368077060612bc1fc83f30c8e11fc5a98b830fba1964102820100be01aa0a6c49706660eda084cab310261e5443a810910ba1b343e1837b0c4a0ba44c78a23063e15fc39289870a96203437b823a82271e440488e5281df) (ReplayFast.packedGroup 6 0x24555881100c6178c55685e5119a28b454e89bd00da014a041caab0c762554423805b130901fe46686bd024101b60a988c514b9018e0048aab01a60afc04184b9138608cc118806307a60444067406380c62aac00482bf0106270c11880d10ef208cc51680d309720a6c3f688cd15722aac06884c5094e149c08782f9174a14fc2a2876300fe222c27e88b707522be2031c0091556034c15f80830972270c118823300c6004408880ce80c700245558811155a014c06982bf010612e43e889c304563b0455c8efb046208cc09d8e710a2a2acc0c38c53198a04941a68d590d561b8468a862715be08bc6fa8d1f156a2b9c0638d2b05361fb4448832914b600045d2818d1c8e37846f480ef1bfa2944031812d0d3e16d476a83ad015601b2041c0091556034c15f808305160a5414d8811037606d40dc83c51d822ae477d889118a63314092834d1ab21aac3708d150c4e2b7c1178d1f1bea2cac2da85af0b723b541d68ab515ce031c09a8aab01a6126c060813a826b39c409a80ab1bc201b65738de901de37f45288abf0f0201b411f40ab81562aaa09ac3cb083e105c02d8502821722d44d1864a810700241148ab3155620441158aad00a6020c4338186810700245558811155a219c04140cd9daa233a041c009155606d4119813b1ce2356415f8811155a331402980d31a2a06e40dd8efb078a08ac629812502c208a41a686ab0dc2189c56f822f1bea2b9c063832900022ae417c81351c8e296c5d28d2b15663b044488de11bd203bc6fe8a5100c604b4041800903762aac4088aad01a606d40dc83c51d8208cc09d8e7118a6331409281611ab20afc0298d151df608ac114834d0d561b843138adf045e37d457380c70652000455c82f9026a03bc5288de91bfa391c52d8ba5156618746958891025a1a7c06685b50a6614c41ac84fd1c12079455f8ced19b601b45508a73118206fc08540838d3e033417785b50826106429985310539018e6fa8dfd1c8e33145568e5b1cba110c2af889912ce018c7188159153e2afc0368e3b14e6393c12280831182336c55041bf96aa16dc523412d957216b42d186231c62036c54f8abf107638ec5398e4f025903367238ec11572141426f8ed5070224040b58abf0a5601b44148a730216233c52387851c9e077471d83cf1c62060c06688cb0e2d04ee47a85cc826b2aac55980d3119a28b445a8a7f1222268c1e586110c96016c0988135129a063416f813b093210542018697065d063645a8aab134629fc488864b0796016c51688cd032a212405a86930a06297424d818d1251061e41186908123293404840c7949a2a8a029c05300122aac06985e3106e08cc15f81c3157212ec55b85a301a2121c25386c5078e031a096ca470215043e0688b7a80a72ae455b8009155620445568053045228b45af89c10dfd014e0878e47156e157c71980091ab2314c3558aab1022331409286e1084e2b7c48982bf01a604b425c8d151a3e2ad43a885590ee60a6c3f68ed511223bec1a8883b00a617942ed8e711d82294453988cf0f0a07741f181830e2e02ac7794053956e002455582bf01a612e41dd85a3138608c4119811100a502ae2bb8865092a06fa029cab715560afc06981310156014c3bf412d956e0eec55582bf01a622442d181bd036a06e43af801509820bec3bf895b0bbe10143de88d90a0a1ccc17b411f888a111c562410f95560afc08780dd00b22adc1dd8ab7011e09043bf410f956e0eec1e5805b156e0c0c24385a300122aac15f80d3012a023c08781b908161dfa087c4b9021e04c2085cec1042901be5858ad3030d0026021832d00122ab455b8ab9047a042a004c00900de047c55d85e315762adc55c83bb10d5047e2548ab280df2aec55c800909762adc2d18aab025a0164243852706061b1419a892d1296126404983ef00de047a122cec103ee1cfc52886dd0429046e55c84bb156e168c24385270606046a120caab0942107c281412d956e2aec1dd8abb156e010c4d188b51572002425d85a3090e149c18186c5012a06ac2e1892711b200e449185c9025908ee45d89b2841b060c1f140bb83ba0902040c4a70b8500fe55b848707e1002655b8abb07762ae455b80090606121c2548ab30f1a2aec42d804307e202540d5808f064202ec11d823d0e660bdc46c88d711aa0adc06e88f916520a0c3638281150615fc16c875509922a5c01f865502fe0bc410681fa80131e340408ab9156e2aec02184870012092c0d540098f1a020455d8043049600245598abb156e121c3c68ab90086025415180ba823f047c2b8423b95720c0c24385a3048902ee55c8303090e168c45a8a2d119a268c47b828f0c9a141449385c90fe100263c680811576010c1258a570f862ae455b8303090e1e342d183f1012a023c190800904760bdc383824480131f0c3c6885b116a28b446689a30012122c0ca88f7017605ac47d8684849723344d187df145d09161228927048f00e41cf8366848b0c0c2618a5b0996149211dc6d3138a2a0a09cc125117604e20c3c781153e08ea040cabb030e1e3455b83c308ee2ae42d183030356023c0408243945a2334326828f1295020646c846504f623d417b808114e108567648214848309041e7423f83ba29cc11f83ce84831c5c0c1423b83ba20ec11d83e2847f27840c1423b965a)) (q (ReplayFast.packedGroup 6 0x1b5c1038d5901722d5209dc6b50d66201a09ac6b3111a1c32069c0d3155504ce33d8723101504b60db8956824f0b040f0409f83460afc561870d013d049615f890f0509047e68a86268237295415f87f48223391c2af8342821f1ad4359835a821b19d428b410b8eba213a082c55f132d038e55c82ff01c5001e2bb8007021903762e289eb01b903ee61e8c5100e2250a077c2f9097a0bd2071c4f709e103860b889030b82062a06ec24d0b89036627582d0807b331461e821f0079034e39283188197068c199805701e6224a05dcab719da33bc10b802f0422293c04a407980f221941cf803b159902de11283ed1c62157c1114099806212d203ccee71dd2175c43284f5028a01e2041c5e30105024e207841b0b2102460928d1f187a34d4586871f06ba00f202fc05f00c2049a047c8e5011b2aac15f80e50119020e25d895081030524098404f8102013c16840819556050c542407f81da22e203cc147158901c661e891480df24445024051816e38ea023cc53155630f441d81f31c9e38ec05b816d071d00fe6f08b90807b17d436d403981e203cc3004037816615dc24a89ff15220504432400980122aea019c6bd13a500be6768cef042e058c108811e80132334004400d92220142004cab9001200bc55681a3007a00dc0198297008e130c26087dd098e16240f4800d160e2dc4283400d898e17940068af6806f233401b85e50066011c4d586b3024100de4668ab9001200bc556829710f200dc04c80dd0ba203644724037808e00cc4d5803701c21b440904037808e00cc01b891f079a2c1a01bc009005e2ab40d188790a6e00f4195858904be08cc0cf8efb1ab2034c663881118a2049414b88db12261b842138adf1bc221b468a8d1f156a37a44b48aa3006e06b41c08df51a56081c3ee8cdb1542230442c80910eea2acc1608047151208140cd8033174a26947608039156618746958aa111822d5411586831bc209f42b1869d1daa0a7c06d81df0c36043c71e8e71007d00e634f803902223b9c76a80ee807f265c0378a73119e00fa037ce4f0c2a391a01fc775148e294476487851dba3bd405d403989ae2c92019c02f020a2ae2017c8cd001200cc11488dd005e011c01f85e5145a26ac54e8121137e00e201fc009006608a415b89c303722ae42dc8229056e01fc1e28b2a80672ae40198047005e0574466803f12322c1a028ca7f021500fe023802f156600cc06e837b14ae174a019c02f119a01bc48c8033131e2052019c0510bc606ec0238ab314ae28b4017837b007e00cc25d8a21135623340378919137a1abc18388b10196152c21a85ad050e01c43ab868113ed01c640684bb0012178c510859b0b5a06ec4e182af0582149c16982dd0cfe172c0b584e302be13bc27c8471134a0e944bb406f808e00bc559837b08762972019c2310466129c019403f935612ec516800107a60be401f897880a328b44668051137a2a72028c047156600bc1bd843b14b900fe52e88b7023100ce11982310652243c16a8033059a26e402d8154807326f444d402f957228b401789c10976233454e402f95722adc01785b90a3100be55c803f0b9e176c0178ab70776168c0478133090e0c0c028839f0072091c04a8531041226840a78078807f00fc55c405390fa26b4515403f956e00bc04c84e6805f2acc52b8ab70012034c0238d59145a00bc2f185e51ce226ac4668a9d157226f428c889b14723b544bf88cd15722adc1dd879707ee09f42d18a2d153a26f476089ab1df634ac559861d03d6157c719803f06060254190840b086e345472380d7084e2b7c1f3822f0ab21dcc52880530f8e144c1a28083077e1944038864d048624d425984b101c617dc15283af1215014e6fa80fb1bc22ccc037402f9572011c559802f1d822adc004851904fa139c119823104563b542d188cd1c66034c68a80d7084e34ac30e81eb1ab22b7c1f3822f0ab228b41dd855f007e121c04a83210126102c21b83ff1c8e014c3b98e7114a203ec7388ab706063b046fa8e331bc22ccc040806e81f72acc34488250d061d0433389d10c6900be55b83bb007e03ec55b85190776121c04a8405007e024c18184e7046608c44668a2d153a06ec253811b005e1d8a040cefb0a4e0202029c0e100a502661198231013104462b7823304622c5c070847b11ea1fb42498838821f23d424940ef962e39c4528878103ba0f3c0c187171de6233c539883b0c2a391a069c91b0d5633144088c5081a308ec0bc40cf9df61c5a063c8cd10f5020e52b8a83068a020a060cef30bd102ae4608ad71285021e4d786cb0ca21072041c89b0705014e23d88f508d5011e0048aab00a60afc0698047015e037404184b902222b82041c1b511ca2ae203fc1b50462270a036c44b0b62021a031c98d10d2190a029c0530012018c2f185e5119a2aac0698b1700da01fc0908811155a28b454e89bf01061af4174408380c617944668aab01a62c5c03689cd00ff2acc2dc8aab045a12944d1878b078a19da036c00915560afc06980630bc61794466805310222ab405584b90fa228b452b8a9d137a01b448e82e9068a01fc4b8808280db00245558811155a014c03185e30bca23345168a9d137a01b2055c00915562044556886700122aac4088063037a2ab42f28a57057e034c02980ab05d201fc4b880828157) (ReplayFast.packedGroup 6 0xd440f182050c3a3b0455c89c115762aac62888e106f60e3c2bf805111560b540098ed503e2391c72781f907c2091439f803f0a8634aa008caad15762abc0d18ab304522bbc0d08abb04520f5c4c788cd11a2004422e4031955e2adc340803101322ae40838ab302ba2aac15f8aad15762b740168a5b00b214dc0d1898f094227a413488e50e1a1d2c510816501460a6403a85ad16361e7c0bf8b5301fe059c21c87b1061a267c516847113ba0e2413e884b13010576466810715662abc04c8aab057e2adc4c7868102ba244453f81b90c22003444a817104b105760188e71156e336c61e8cc70dae03441ca86e1155e2ab4103821f03c6356456f83e701322aac68a816914621d440838d2b01562acc30e8b55047e38c41a88df5115607c47608a5100a2314c7238e4f008e049e5398271022b291c0b6828c820f2ae4557809915562ab455d81a314ee2bbc0d0817d01d2130422e4099956e1acc018898f171d00c655d8aaf155a068c55b81070666032c04c8aaf155a041c06583a11576336c61e8cc70dae03441ca86e1040e087c0f18d5915be0f9c0d18ab71c62238401889111c8e2ae45438269156634ac5358d150c3a31440ae8ed507ca090c11f87510576220c0f88e4f03f23b041f082450e7e378440f409995560afc076805913ca29ac56e82b504620ca42568ab9155a2abc52d81c905f21ec404c4031955e2ab408380cb157600c41348ab880632abc556810703122acc02981a3156e027455c80310b5a299c53286b306662aec1e6866b0b5e28842da84c309821f4c41581ef0c4a09545454031955e041c556818915722adc4c7819d006214dc0d1809d06662aec4c78681024e19ac2d781f309da2d4c1308115118507ce0d1809d01960ccc55d87d110562434078846108a60b0452d836f0b1e0e741cd883883e3082c572823c83131acc06583331576068c55b898f0d0229dc57788db03e203c42308453053201d45a98ab90a6e11443da85b106e5041e55d8aaf155a068c55b8a2d119a0a6c61e839519b6034437081e3198e1b5c5578aad040e087c6ac8adf040a2adc71888e10d6608d44888e4704d62acc695861d00a6205c586835104762ae468a80ab16aa014472781f30312299c49b8ec1052e39741f082bf01da033444a81070c49062655b82351222391c7188d590d022abc55686b3018e09ac559861d187a336c0688207198e1b5c6958817161a2ae468a80ab16aa014472788e1052e0afc076889503110a6e55582bf01da27940d28a6b15ba2254559832904560f644c78681157214dc52d82f9002a2b4424888b702be27bc406819512ea03da14bcd59187a1b5c06883950dc2087c56f8817161a0d440f981e3040a08ec76083e118a200fc39f8ed5048909ae5438ab8846b08d455b424595b2233c1358785048a088a146caad040e331c6ac8d1505190a565aa805085232a1c55c428d9c8e291c36e8e5b1cba0d1c39f89630d1a00fa10dca57131e28d40c58a5c80fb30f4028807d110503367608af5043607741e78183019a0902145cab7131e1a0448e866304ea219c34087c7050e1d5c41187fe84f729cc441827a850f263c35c84d906490a0e2f28a5f132a2922140c6810b8e10b444c821301ed099e727826684d308c411988e4804f39745568e5b02560e042208027007609a2133ca47046f08dc11c81dd04ce0f8a122ce5b1cba110c0ee8967079e2b4c122427b9c9e291c13840519bea0142138cec104d5076e4c786250dd61f440ed426d84561c6a135c237047207741e782678306033c76a885284c70ba4583406787a204e40b980671ab2010c66c425f90ce15b2123c88304b60414123425d9bc2085a10acde10429083615d888304b6041410640f9827203e2110c8530441096e2af813684ab0b8c3fc424794a21e0412342538d66039c719898f171d08365288a73119e086c0ec8241041909362f287cb131e17b2125c7811076091e0ee8a73079e233c122c2410305090e1f2838f1bd60d3a00ac011002a1132068c39501a22aba067cef5019d076677981d884833bcc067423f9bd625a20eecefb03b907de20081f6847b1dc40fb423b8ab207da117c4010ee508963b8877284171dc43ba41938326082a10fc9210415085e246892a842b123471e404f809e2aaa108c769157504ee35f813a80ff179403f403995f600e20c3c187156108264a18aae80c72864031411d823a2aea0d4c0150351079609c8cdb0db21df40f28aae840b0f9c11741e995be1d1411741e58af622ec0d341e18bca04820efcab9005a14dc08082c8839b03b40e641ad835a2b041ae84be839b23d43cc41bf95720c0c2d18537020200b41e341bd85262c220c6c6bd136d00ce466818d006627220dcc0ed0d6a233449441b78bca01ba0dac6b70e7106b66fa860304b600fa0cdca35031506364c789a3119a28d44c34033934600ca0c5c63b0fdd04e609c8aae81eb03a407a4081955601340404147956634ac30e81cc81572abc66d8146807b00f400280aa82bb2ab4557820719b62aac4708c51198e356461e8d15071d04ce344813282b30eec119832914b60c3c3de415584a609740e7414f9c8e157c41d4149987a2aac62888e10db503ee66d8aaf1556238407d4147840e28f20a2c68107bd00de55582b9006d050e5a981668283064c69a40b9987a)))) (q (q (ReplayFast.packedGroup 6 0xa42059cab90a6e1eb40ea83a680f711cc03d406980d22ae2054c09f1571028e760855f1c8e0444133409f93822aec1148b5e80f71e5c03d401d956608a41dd85b9016612843fb877f003a0394272408183a213c2035ca731c9e1034032ca47002d010600883bb156608a42dc8b2b1571005e7608236802300440208ab314ae005c35c86bd0afe0712023c4c107a61daa013cabb01d2039452d8a210b5a09d44fb812d0cc5005e55b801100822acc52b898f119a062c174897d156e263c00887ef16a601045598abb004e2abc00b82bf1572179407683cd0936011c046833314de09a452d876b0249011e55b8a57131e062c174868110ce03dc51f8063145a233454e8987137a15fc4d4851306a60a2c3388187016a29941698a0f108a22bc2c2805b11fa040a020c01100822ae455b898f119a062c5438153136a15fc3c480c680831ae435e8a2d0afe1bfa013c011002e2ae455b898f0d021acc12f818b147e1c1437c87031576009c5598a5706f60ba4141821b0afe2a0c4c0854b0036203428e876d04da19ca013ca871302247448c857f068a031a00dc6b308f9005e55b801110ce2aac359898f0fca1a0451f87270e52062c12f8063002e2adc555898f0d662ae45438b8e802f2acc52b837b00a60ba410d857f1506152c16980dd0eae1db433087b90c6e27da008cabb0022179455b8ab9002e006c55786b315560afc35c86bd0afe1ad4556853703462adc02c802d0942043c04689411566239416c800f02ca2a0c174879f139a0b440718388803706dc7238cdb187a331c36b80d1072a1b845578aad040e087c0f18d5915be0f9c55d8011002e1acc5558d1502d228c43a88c530bca39c47188ab71bea0d44023823b14e6103400d8e471c62336c61e8cc70dae03441ca86e1155e2ab4103821f03c6356456f83e71576004458b80170d6a1acc5558d1502d228c43a8835104762adc6fa80470bca39c4539840d034606f455c85cf0bb600dc76a878103ba0f8c0c182411d82233a00dcab31a56187405c8ec100a208dc7278114802f2ae455d8011156e019400d84a1155a00b45578059057e14dc2f281a3131e1a0446681b7171e146c04688e5002e003c0b28b1b0f3e03fc168830d05fe077c27885611011006e0328ab9157600442f28e710b9e176c58b8d5919b630f466386d701a20e543708aaf155a081c10f8adf156e263c0f186811c62081446681b7171e0d7c28d81e10dea391c760806b0c3a009c55b8aaf1576004458b85db0b9e2ae403281b7131e17945c788cd0a36078437a806b0c3a3b044d48e47187a0e5466d80d10dc2078c66386d7155a081c10f8d5915be08146fa82bf0a6e39c471880b31daa02041a8823b14a234540238a73119e1e140ee83e303060904113801a804f34ac40b8b0d06a208ec5288027155a14dc0d18e5d043224dc0b38b53007601d43ea8380804f20ec5398237148e345472780ab0529006e02082810036009a020cabb00222adc4c785e5171e314c0db8e47187a0e5466d80d10dc2078c66386d7155e2ab4103821f1ab22b7c1028e710b9e176c71883510476294441d8a73046e233c52387851c9e077402883e30306090477385d7008234541c74081955e336c36b820701a235645868d1502d101ae15f8aad03462acc2c085b9016625640bd80bd00d610e416885dd03b5019655d80110bca2adc4c78b8f155500c661e805100ca220a008cab7155a00c44e08ab90022020404f8abb04d2336c61e8cc70dae03441ca86e1155e2ab4103821f03c6356456f83e70062270455c8d1502d228c43a8808107422adc34089bd137e28d4008861d0a6e3b0455d81a3131e38c404e8a210b3e166c05182bf14d62b7402c802d0e9627a473888e5039e026476a87d102ca045c0958d2b01ee1e7c3b280ab0bde2d5411f8a9f026e29443c081dd079e060c12088cf14e620ec4cb8e47110618546298242814700c455c89c1156e26f44df8a350022263c555837b15060a2472380311d8238c404083a11ab2336c61e8cc70dae03441ca86e1155e2ab4103821f15be270455c8d1502d228c46288aab11c20e3c11f8a9f03c60f9c3a8823b156e004430e837b0afe0b5404c8d2b0486220c72781f907c23b54122873f1bc2207a04fc9bf0d020b5401682e90afe229455540998a862aea040c8cd187a0e5466d80d10dc2078c66386d7155e2ab4103821f1ab22b7c1028df5156e00c44e089bd137e28d455c80110c3a2aec7188d1502d228c41a88ae7013208ac1148d2b01562d5402888ab03e2027c04088cd137a26fc51a8b79131e1a041bd89ab0afe194408c84b3115e27444e78199101a1c84387869a8103314c05182bf046608c45568ab90a6e068c07688f5079a069424d88950652051431282f912e62d4c054808116620b42051ce7112523b0466d8aaf1c622adc61e8e471c9e07e41f08126813f18747608ab9187a2aac62888e106f600fc2bf875d002607e472383e10e7e3b5412240999ab2336c61e8cc70dae03441ca86e1155e2ab4103821f15be38c401889c1157234540b48a3106a223340f18205156e1a044de89bf146a004429b8ec11576068c4c78a210b5a0264535809f0e9639c47238ed50fa201d411d80f713ee2d4c528816b128a1e7c0ff83810bde092a04ccc3d0dae03441ca86e1040e087c56f8df515ce) (q (ReplayFast.packedGroup 6 0x27bc4f889ed09ea171431281db05c2084a02dcab90022356455588e118a230f41ca81390dc2331c0c98adf0046179473883bb0abe391c0f186b3003218746fa8205119a26ac09f81e1012a06ac6f08e331a2a10dc22f81a702662c34585835110be053c441806a80af2ab4557820719b6331c55588e118a230f468a838e807f0e5409c86e1043e22ec0c9402380220eec2af8e47187a0e546288aab11c204e437081e3003218746ac802307422ae42d18057198a0ed40c98adf07ce15f401f8d2b1ce20504586875100b629c476082691a2a0b54104857f16aa0dec11f8e331bc208bc54f860914a2053c13d405b8e12016a02bc05b10ce008c55c80470022168c18183bb15561acc00c853b0a6e2abc0d1857d020201bc4e08a71049e047426f822b046609a413e85b503a6072c0ea84cb0cb20b5402b826f0afe07ec25a868f0cea05fc34d821d00ba29ea037c70900b72aac4708c51187a0e5409c86e1198e064c0f18d5915be0f9c5568aaf040e336c374875100462ae400885a30742157c72380190c3a15f401f8d2b1ce20e4411f822f1d82294402d82bb029e29cc1388a471c9e220c719806595561acc46689ab0241016e5568aaf040e336c6638aab11c231446ac8c3d1a2a090a01fc333029a03c407981590c01008e008855f1c8e30f41ca8c511556238409c86e103c6006430e8d591bea008c7388ab90b46047c56f8ed5040a15f4695803f155a331421d8141161a2b9c760805b0afe0dec68a8e331bc2052422f885f16aa294401c405b807e1c24556403f80222ae42d18aab0032008c2be8c3d072a314447081390dc2078c1dd811f1ab22b7c1028ed5060639c435989ab01a637d429b805b007e219c21d8ec100ca27044de8a710afe137c282851302c20dec347867502d638cc18286851bc20d44480882510be157412340658e1200fe55c80110b4615f46958d15007d016e00883bb04fa093c3848ab900220eec13e8b2b045234ac68a803e80472aac02d801115720c0c2d1853708e62a1c0808d2b1a2a00fc01187090466270447a80b280b72ab455c805b002b00442d1843b08e628b41dd801900461c2411882330afe093c032847313560eec07880f30fa61dfc0008015116e101408c809506f603f2032c8f506f60edc1ff809480b700441dd827d049e1c2201fc0111ab230f41ca8c511556238409c86e1023e2b7c6fa80190c3a1ff45868ae701f62d54455825d029e3b042af8e4703c6081411283e119b62abc10381a30d6626ac0698cc7007e08547278111019a09c42ae85ef04461c8c101873f03b638ca009c8b5145a004c53f857f01c101060c28133086e025201ccec10abe391c10b814f14e6233c1388785148e077472783cf042a060c30d8113048100660088ab91566027c3848018806f12944d3861680431c4c21d857f0e11007654f81f714a2220c10681051c9e016c569401980222ae401b8abb0072179473885cf0bb600846f08ab3155e0adc6968d59187a0e545568cc7040e068c0d081791066275c56f886d0082016401683c719b61b5c0b988191d82345405580191bc218245aa806f02aa11fc4998095088a095a00cc0191c66185404740199daa00b41d0820d00f2006400e405b94e6110c03240419ab230f41ca8cc702f2275c6f0883315be21b455c8aad155e081c01b8abb002200e42f28e7100420e846968aab18a20ed447086b30c2a05cc71988191daa3b0466d86030c1208341dd813f126602540c881f480732acc55d822900222ae42d1855a8047233401140219566004401d8020804728b41dd8a711539008601b83cb00b637d455d8de115662abc15b8d2d0022356461e8395155a331c10381a302f220cc4eb8adf10da2ccc01085e5036e39c47198cdb0c5a1b5c0b9885f01ce096c55c80230a6e0c0c76a8e330776268c51688b5119a065430886b3027e22040d585ef16263b0410640239556314c03e810514e61dec00b810b1a2a02f2010caaf155a068c4668ab3006e2aec11480110276159c55c83030a6e068401c848f00421e5c26e40218b46008401183c702ee0842010c0210f82037a01bc041006d019e02383bb0bca05342cc87d28077233401d404195660044466803b945a02a454e4037957600dc0088aaf155a00ec5598041056e1b3c1dd810f119a26ac09f81e1018a2ae201dcab315560d6c210822d14a900de55d8d59187a0e54663817910662b7c6f08df5166602e47388aaf006e29cc01d8cdb0dad00ee55682071ab2345406140379566356461e8395198e05e44198adf1bc237d459980b91ce2275c4368aaf155a081c008855f1c8e031c11680371bc202e40638aad13561acc5578ab3045216e43fb822d002214ec1dd88cd0172068c0908ab906062cac5af85db098204fc52a8095037a12dc091803b07562dda01bcc53006e1dec112822f10be1cc403340379daa2ab429d85b9077608a40d18ab916562d7c2ed84c114aa06f401b878103ba0f8c0c182411d82233a063ce711556031c4d586b3156616e400883bb045223340f08b2b1571031e6ac8c3d072a331c0bc883315be37d459980110abe391c4eb886d155e2ab41038aab11c23144033885f044a1dec359853b156616e41dd8229034638cc55c8b2b0bb604fc00b8095148e10cc2578e4f05262d3a05ecd2d156630f40d640b99566) (ReplayFast.packedGroup 6 0x13744c7879705f9005e0088ab90606005455d8537155e001c00c89f9007200b40df8017116a2abc02c81bf00fe2ae40d1853b057e29fc07e86bd0b460c0c26e898f0f2e06ac55780fd13aa1af40bf84dd069207f43cb85490589005e0d18ab9157629fc46c88d71506005c5b18a5d0ede08cc072808902122c8426a8471010100e61e588cd0492071c504401d8a6e05941d3401794b6236446b8a8301fa0b6445b83c714d1005655d8019008a295c43380150022001c1dd8017007227044de8197157228d428c8aaf0076023402c82bf003a2ae201dcd150022001c01c89c1023a2ae428c85b50b4628842e7804707763b0400b807f1ce2391c6ac809f187a0e5466d80d10dc2109c56f89130032187400a8c53008a065c1818aaf011a077c66286d700762c343a883a10abe34ac01e8b55047e08bc5288059137a128446680571c6604bc1a880bb029e090c44180a2808f2ae42d18303008d0076118826914aa132c16a8a6f019215fc5a98145003a0432023c7650a6214140388b4a807730f466d80d103ca151c0b440398e12011200bcc3d19b603440228011003218746ac8d15002e2c343fe803b1a55005e6ac8c3d072a336c06886e11a2a189c56f81e9008a23346fa801518a600442af8e4700321874573806f00fa27044de8ab91d82027c69580390022011455c85190b6a168c18180191d820474723855f187a336c06883950dc2356431381e915be37d4573806f155e233400a8c53000e187429d81a309c214dc00b85051ce2294403886d904122d5402d814f00ae01e201cc03d16aa016c0a783e10072179402b8e7100f100e60088ab91daa168c1dd800714e200e41188233008d01f6384804480f3028c7198050807337d44558ab91bc200e2038ca3b0fd603643b2405782a6086a01eccdb187a331436b803d155d011e0e68e70808b2aec0038aad008a004400a8ab90606011c2d18aaf011a077a022cc3d198e05e455680190c3a35645578cdb040e1b5c68a80571c8e00442af8c3d072a331c0bc86e103c62ab4557820719b61b5c10f8d5915be08146fa8ae700de001c0d180171ce22ae476a8071008a1cc43f585ef1d8229443c081dd07c6060c12088cf14e6053c15d8de110bd01c668a8e470022157c61e8395198e05e437081e3155a2abc1038cdb0dae087c6ac8adf040a37d4573806f000e068c00b8e7115723b5400a8c53071e22ac02d814f14e6103476088cf047207741f181830482033c7738ee910a627c427c8a471202393c10a8de10c3501be6fa82251bc2217a02dcdf51156097200ac0110032016c4338abb1572233421d8a57002a001c03f826300d638cc7388ed50b460eec18186b30abe391c30e8d59187a0e54384803b027e3b044e08d2b012a2bf46f081eb03ea2b4c4978cc502f21b845658adf10da117c528878103ba0f8c0c18241119e29cc0a780e7161a34543fe406b87761acc09987e5086e00763cb8094802b006402d8cdb187a01ac66286d7072a034437081e300222ae476a8abb0b460c0c1dd843b1bea1acc723861d1ab21c2401d813f1d8227042bf8d2b159614641bd8adf04fa38cc04a87db15fa3784102843702c62ccc099881716162c3442f801d1ce2179400a406b8022001c02d8aaf1576068c00b8ab90a6e2aec21d89ab119a28b4433801900a600443848507138226f42bf8993074e144c33a89d880b72aec3598011027e26ac4668ec1155a2ae429b8303187a0e5466381790dc2078c2af8e47000e00646ac83bb0b46040455782bf0346005c7388507024237843078e33012a06ac4978321086e12bc68a81330fa2189c5698b0b15be21b422f8a511daa1e040ee83e3030609044678a73029e2a7c5998df5008e1284016805911ca0ddc52a80af010a04f202bc1691619005e15f85e501da1e645618add046223d2003c0071576004455c8019002e0eec020c9f9155610ec2bf89f914ae2a0c55589a7157629fc3598a2d116a10ec069817102be19bc4e48277157a0104169403f934e1acc1e488a9078e132c55e87c0805f269c35983c91152181c1e340239102249a00bc00700222ae4556801915760eec55589a713f229fc3598a2d119a22d409f89d300822abc04a81a3081610dc51989250a3203f400989c1010e1684124400795762aac4708c51003218746ac8c3d000e2c3468a81e4800f2abc00c8aab0046179402b805b1c662ae400383a1002239c42e785db0776157c7238c3d072a314447081390dc2078c359861d1ab237844978cdb00e200fc56f886d04a6117c0a78a73081a005c5238e4f110618245aa8709007604fc4e08d2b012a06ac0fa802f198a1fa202dca570d66263c0c587ca800f004476a801914ae179473885cf0bb60eec61e839518a22aac47081390dc2014c359861d1ab237d455788cd0e1210ec01d813f0a0e093476089c1137a15fc6958913159602546f0898b132638cc28c85130d1e2b7c217843704fa0c144368b33000e04cc66d80db041a01c442f80f91619015e55588e118a2006430e8d59187a331c02b8b0d1a2a069a02bc05b0742004455588e118a230f41ca81390dc2331c0c981e31ab22b7c1f380230bca39c42af8e470ea201ac719845f00ae08fc54f814f14e6103400b8a471c9e220c6f0860880d72aac01185e50d66263c5c7405d955a1acc7738ee9044e))) (q (q (ReplayFast.packedGroup 6 0x667238ab1155e010c6ac8c3d072a345406b8cc702f21d143138adf001616e4559861d1a561ff458687511c62001c55c808306a208ec0a48b5500a2393c0fc85e303762ab425d8ab715563b041f0805318a237d476a85b50b5e081c04e8a210b3e01741d6878119b60062018c0070a7e026c445402f800e12ec273402d9c9e060c523887f0181002e557800b000e020c55c40199a5623847238c3d028e1cfc56c88cf03b20f3c0c180c11dde214c6f080b680172ac4016861d155e2ab410380070a5a331c02181bb0bc6356468a8e47187a37d455c84bb00320cf41a0833b1ce20ca404e8ac7156e38c44c78681109611d413a843f0b7606745558c531d8202c404c8a21023634ac2cf859b1daa05940078091075a1e7c27183811bc201c442f881f19b600c439f83270016393c11182208033001c5588aaf157212ec28c8007155a14b40dd8a7d0bc612ec4668ab7131e1a0402482f900320ca407a8aab005e16b434f804b123e2c1a017caad05f20ca401a822b156e001c25d852d0376178c2dd88c7123e07b434f81b309b609940eb4019956e11d455b80190a3d00b60038ab1155e010c2f18ab30376159c55c8229000e2ab429681bb0bc6068425d8a81119a2adc4c7868108ea0f5c016833b11a100b628f83d70b7500ae0158681131e219c143810d04a20a845a98055137500ae2bf86af043500a640682d30cf61a12012c98f1232066c1744021937a086a00cc84b0b75005e21d8a5c800f001c5584015931e24444c04007800e006400b87c313f22abc46680150f1a295c3458029031a15fc0e24015800e006400b88cd155e27e455c8abb0d7e2ab429b81a30042009418185a3020200b43c98795063e000401789c9155e1f0c55d86bf005609fc01f80cb0666056400a8066805f2aac15f8059005e2aac00080eb078211cc318849d059200f4107402f89ba280c3cb84a500d200d41e382c900be183a016c01915762ae401285a306062ab40108007002e233435f885d0aae2aac03f81bf007228b41474025800e00641968ab68043001c00c8aaf004a0f2a00bc0070d62005c559807906b62aba00bc019002e2ab40108ab315722a1a015c27305cd005e5598ab900322aec00386bf002e1e4c3ca8b73155e06840168ab3157200ec5578057066611cc1818abb16e60adc4f3802a805b01e40228ab7005a1f3c5948a03138e269c3cb8aab00d20b1c01a89e7078e0312016cabb15661e4c3ca8b73008a2adc2d18303155e06844e486bf04fe2aac02c802d066e0cc4265897b089e0f1c0bb808a805b2abc35f87950f2609fc5558b731566217415b89e7008a2adc1818abb0342272429b804f0f2e13745118675077a02d40234017957214dc55980191576001c35f803300f200b43e687cf150613744c78797156e0c0c2d18101155e01a401a83c7002e183c0308025038200dc501402d956600cc03c80191576001c42e86bf15721ac45cb82bd0d9e01ec55b83030b4600bc0df806d156600cc03c802f000e006455c885d0d622e5c15e86cf00f61afc557835b11ae236455b8abb037e00b455c8303155e068c15e82290a6e1c0c13f821d00fa0c840d48a5a80db00e4516828e809f2adc3e083c700dd011635f89c9155e14dc42e8681131e189422a8615136a02fc4e384a5155623641cc8b29036a0b1c02c80b513ce029c03b403d90ba1a0405f806880772ae455780570f2a1e4c55d86bf156e00ec3e78b2905ce00040228aaa80772adc4c78ab9155e015c3c9879513922aec35f803b16e62abc02b82b713ce2adc19987930f2a272455d88d514460e5c16b8aab007a11a4027403b85122aac022803b0bc901a6181853700d900be00c8abb1572001c559803300f221743588b97057a1b3c03d8ab70d7e2abc01481a11556269c139802f00d226fc13c406f956e0c0c037836e80fb26fc55b853b1572168c1818aaf0a6e0e9c2e1816b08fe196c0bf84d311461f140fd407b8d7e263c30a84dd155623640274079800e006402b8aae80672acc55d85e5006500ae29b885d005604a41b44033800e006451688cd065a00cc55b406f8356112a023c0590d7e1ac4422853b0ae2129403d804680db2e143d6404f8a6e1afc42e8681131e189405f845b0732013a034cab70606280c03d81c10356112c5bb402b911200aa02bc0250795011e559821d06e2290c0a5806c80770f64260803a808b0164163849d0342069431882c9062e263c05680850c5d00f60d283db14b600ee580880280670a3c0344019800e010c5574007945a001a00bcab914b6132c2e140118e6e04c2003c01111aa26f40038a9d15590056047840b134e2af404a4007800e2abc00a8abb0022000455c81a3003229fc4de88b313aa05fc322858b0fa21db44ef892511aa252413b815102ae2a744538a090bf60aa43cd82cf0b4a16fc29c81af06fa0acc34089f68023005455d8011003227e400b8aad0066270452b8a350436268c55c85a306060eec03d859108160fe2019c019002a27e400b8aad14ae2a0c54e4023846603941424017802a2aec0088ab90b460c0c003801913f214dc0808017138226fc2bf8a83146a0b541e3802300fe00e2011c01115720c0c00a8abb0b46005c4e08537020200644fc857f05aa0f1c4df8a830c22268c51a8ab90a6e168c181803300f606ac01183f88073) (ReplayFast.packedGroup 5 0x28b400c82bf0046003c115822904622acc253819f14ae14fc2a2801f14ea0eec2d1830305ea146408e827d074e2d2c36280050b460eec0038083145a2334001863d00360c2c3598b510da228d41908001086a1b8c194889f0021001600e89bd146a0014190867507e2183c323830b002e121437a8409024601344a740058606168c1dd8ab1000e29d42a2853f094e149c4338685043a20a44068005167213ec27f8501014205d451b816f090a074c0e580210061003e5578ab10086006400385e31572002c41b800f004a001c25d84e6804b001c0dd85e3026a2ac44338ab7131e1a0407b862514ae0094013400f800e2ac455780430032003a010c75305b5007e1148ab31562295c11580070bc612ec5168867156e263c34082f5030e009418382f90cca0ca416a802a803b2ac42ec85750051006e2d183bb000618f418584b70642264404a4019800e2ac455780430bc62ae425d80830a4e23346fa800b10ce356461e83951a2a035c7238aab18a2238435989ab0272189c0f48adf003208ac1148233046205845598d2b094e2b9c30e80d31daa03ec5aa88ab00b608f400e8ab114ae219c4c78681030e0dec10d8025003600842a5401d956e38cc035855f029e01442ae8e4f022210343c08ec1119e07641e781830be6030473888608033001c55c85e30976139c5588aaf00162ae400385e3119a06ec5168aab13561acc55b8019156e263c00384bb0b720f5c23a8653033a0bd200ccab306f61acc43386250042018c52b8053043600942a588b101ba057a007c5e303762acc2b382b70b7208b407480230771002e0038aaf1562010c2f18aad001616bc2da8b2f157212ec0078019057e2b7400f801d094d007e0038aad01ea14ec18185a3097614b40dd85e314fa0bd40188201013a0a4c19481b10faa0bcc03982d08033001c2f1801906820cec194802e8033001c55586b3165e12ec2d183030bc606ec17a86c5027e0602007c00715622abc02185e303762ab42968ab90106356461e83951a2a035c66381790e8a189c56f800b0b722acc30e8d2b0ffa2c343a88ed51c8e2adc718898f0d020d4411d8019057e03d456e801f067a0cec2538e710652059400781350e961e7c1c087d1107603dc5398ec10bde1034467878101562d540ec8051005a0f3a00fcaad000e178c15f8add01ea1a044c784bb0a5a06ec53e82f505f20ca400f81350e9628840f380750b5a050a00cc00700320cf40328ab680332abc0038ab11572020c00585b915662aac35989ab01a62adc1bd85e3037612ec51688cd04fa0bd418382f9003208ac19482d50afe160c4068721169a029416682e90d5d)) (q (ReplayFast.packedGroup 4 0x20c55740018002001c55c84bb119a003400185a30b2a002c0038ab9000600141a0833b0652003a002cab9155e0034001800f046608c4002400b9562001c5568a7510ce00044d188b5145a06544fc800f045600444fd800b0afd004600384bb0a4e00745a54005800e149c0dd8a7d0a8a000c29d84bb0606168c0028ab100020eec08e809300621d8c149820101ea00d402087dc801f001c25d84e6801b001c55c800315022aca005c001116a24fc0c788d2800b001c00285e31575001655d8007000a06ec5574005800e2ae40008003000a236419e834106760ca44948135155d0016003830301a9000e55d80070bc62abc0dd800307662ae2001c00b1566001455782bf000e06ec2f18ab1156e1a0400088b50006219c516898f1222268c00688cd11ee09640ad8187045611b4386898280072abc0028aad156e000400380f5057e06ec2f181b9065a20dc56e81c30652129c0018ab8801708a40028aaf057e001c0dd85e300022adc38689a3002a2adc000832d09d1001655d8007155e06ec2f1800507662ae2002c001156e24440038aab131e10fc2f18aaf03762ac430a8ab9065a12ec17a8005033a2acc580822908c220d2002c001135e061404b8012800703bc00340019576001c5588aaf0086178c0dd800b10ce2ae425d8527119a) (ReplayFast.packedGroup 0 0xab1000200245574001800e00042f18aba80032aec0038ab90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404089008009000000040002000000000000040008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404089008009000000040002000000000000040008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404089008009000000040002000000000000040008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 102, 157, 174, 204, 207, 219, 228, 231, 235, 242, 250] 0x404089008009000000040002000000000000040008020000810000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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

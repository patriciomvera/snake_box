import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x14224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43a839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11e88c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd159b244)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b837) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x120890)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb956b236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xd85a9248)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f88e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xe618c29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5563234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f63cc6d8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1422741081d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xcd593242)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdbdb035e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc3d802fe)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd2d9e33a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xcb58f240)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1d239434865)) (.fork (leaf 0x1762ac4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12581a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1da394668c5)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758730c)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11b806)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd65a5348)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac738e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcf597242)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc05792f0)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xdcdb2362)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5b8af) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc357f23c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd1d9c336)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 9 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x102a03) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xca58d240)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x142854))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd95ab248)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2dc5789f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc7587b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6565234)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac728e3)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043e879) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xce595242)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x72064)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbf57723a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xdc5b1360)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da394628a5)) (.fork (leaf 0x16228448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1ea2d452895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc4d82302)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5582f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123896)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be36c6b8d3)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746689d)) (.fork (leaf 0x1021f43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x121812)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xdb5af24a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be35c678c7)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc8589310)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124898)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f63cc758e3)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x122894)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3a472865)) (.fork (leaf 0x16224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd1d9c244)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1a233c668cb)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xc9d8c240)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x19222424809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc658523e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb5d64234)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45a839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1d239c728e3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcdd94242)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11d88a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xdc5b124a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239462865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc4581300)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x123816)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcbd9031e)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12589a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb7d68236)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x124818)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122814)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc0d7a2f2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1722d452895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc357f2fc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd259d338)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1de3ac678cb)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ba354668c5)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758723e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb6d66234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722d454839) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd5da4346)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xced96242)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x73066)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbfd782ee)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb224a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f80e)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb4d62234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x121892)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5a034)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xdbdb024a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1de39c678c7)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x120810)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb8d6a236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd0d9a244)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e80c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12223c46889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12681c)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbe46d84fb056d0bb62ae851885d722e4451832485d30a9443342e785fa2b4417f42e59376263a171ca6d085605b2170c991167a263a16dce8b07963a3216cced308d23b52165c7e915f21f9a163c88715050af6771813f1dc90aee56f832a854b20ac15242b99492298215bc5d1160e174a15aca5511e62652156c8f3034d0aa60ca81e4852f228c14b42a5905203fa0b9c17314d90a8e05080c902190a863f787f115050a7e2d18b070b410a661ca8ad1072d0a5e45888b914e60b4c192429390de2cbc434429181d204320dcccfb037233f2147c7e116461f7a121c24314e50a3612f81a6850f29d41c88399007e0f1c085428594da041c211816884f729b430c866484f31d64433427190de2c8443642679446204c433416d82da29b2132ca6f0fde1fc4348869913f627dc54186d104c71b3c12e42618fc62c7c3f3425f91f223ec07f425d8fe61fb4086425b85ae288c433425990de21b4590425788f229c211fc877047d093616e82df01f9090e1178843047f21ec08642378c3223ec2ff42339022205407f422f94e620fc0708842845b0b5416880fc845709d40d1422985b60b6407e422785720afc08542259e0a3c520cfc19f1ab9088e0cf8d5a8443067c6ac4219833e355a10bc19f1aa9051e0a38c70840b051c6374203828e31b2100c14718d507fe0a38c68829b053463141fd829a31820fdc14d18bd07d60a68c5c83c3053462d414f829e311a0ecc14f1889075e0a78c4283a7053c62041cf829e30fa0e5c00b186d07260c48be4838706245f141b783122f820d8c18917bd06be0388bc2830306045d941ad83022ec20c1c183174906360c18ba282bb2e540c6815d170d06a60c68b82834f288c0d2c75d1255068e19b832483431d0449e8774833f35440008d52830b20244058a8282d305a4536416791fa23fc07f416597762ef40b0c52f14dd053e61d81131879053662b8c5902131884536810914e104b66398c75025a29aa0a3cc65022e319a066cc29184e2ac45ff4073819a304a005c00b1846304c0a2800b02c60624611807317aa2f945fb800b031201c46118073184a302c6068bff17e62f8c0cf8bd2828b2fa45568bea80e7304c5e58aa31799002e0d0807303122f9c0b18bd9030a2f240c08bb9029a051c0a7816102ca05140058f131e222d22005c00b16ad05160a28b6482cb05945b7416182c22df20a7c14f1719051e0a38b9c829b059c5d540738312058c038818103062fec5fe8beb17ca2f545eb8bcd178a2ecc5d281a302ba05345c28b8717022dd40398b7283472e542dd8b90834306240b18071181e30445ff819917ee2f945eb819f97862eec54f8bbc83332ffc5f48aa917d506360c68b71021e2dca0c6c14d16e906265ed811517b9058e0388185178d01c60c4818d02c605740a68b9717322e445c28b8717022dd40388b72831b060c5d3418983022ed20c2c1850306059c5d4418583022eda0c1cb9f00062e820c0cbad02222eba0b3c14702c62e6a0a3c14f028e2e2a0a7c161029e2dea0b0c16502c22db20b2c16502ce3c447878b4682cf002c5aa4165828a2d8a0b1c14702ba2e220a3c14f028e2de20a7c161029e2daa0b0c16102c63c3c7868b4482c7002c5a94161828a2d820aec147029a2dda0a3c14f028e2da20a7c14f02ba3c347858b4282bb002c5a8414f828a2d7a0a6c14716ce05340a78f091e0e2cfa0a7c00b169905360a28b5a828f051c0a68f0b1e122d020a6c00b169d051e5ae814594ce2d62005ca63169500260048af1001505060048aef001504fe0048aed001504f60048aeb001504660048ae10015001e0048acd001500160028a93000d045e0028a91000d04560028a8f000d000e0028a8d000d00060008a8b0005044e0008a89000504460008a870005043e0008a85000504365348a6514fd042e5338a6314f903fe5328a6914f503f65318a6714f103e651e800a81ef272400540f1938e002a076c9c5001503a63b9800681cf1dc400340e58ede001a071c76d000d03863b5800681bf1d9c00340dd8eca001a06dc763000d03663b0800681af1c8400540d58c6e001a069c635000d03463198006819f18c400340c98c5e001a063c62d000d03163158006818718a400340b78c4e001a056c625000d02a62fe8002814b17e400140a38ab2001a050c555000d027e2a88006813b153c003409b8a9a001a04cc549000d025e28b8002812b144400340938a1e001a048c50b000d023e28480068117141c00340878a0a001a042c503000d020e2808006810313fc003407989b2000a03ac4d7000501ce268800280e3133c001406f800e1334002406d800e132c002406b800e13240024069800e131c0024067800e13140024065800e130c0024063800613040004061800612fc000405f800612f4000405d800612ec000405b800612e40004059800612dc0004057801212d4005405189620022024c35f0011011e13380048087097400240418456000201fc113000900f604f800480770274002403381320012015c095000900a60498004804f01740024025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6b42588d3a835b001c6a441a98352080c0538c5103f506a60968c7a831b063410081f503a6313a0c6c12d18f105960d8847902ca06b40c681a9093d147e3048a6e8a3b23c430284d681d7044c099810101d50f2646b888f06510ec6089836b01de03aa1d0ca7507920e821d4c93912760ec41d44231800208ec1b482308573044c098810301d5002600482b8873b159c1ce42f580120bd20d0c005034108de08982368a3330a42f38c268967109c0048353091e12ca28bc5a515fa16aa28aca6f0d322bfc34b4299853229d2289c66914d9144634a8a6e8a1f1a4c537450d8d3229ba285c66b14d914263368a6c85f30be4539450780021cc2282c91714e9140e09f8a3e895f00143ba4141828212ba280c1150ab513fe4228a7289d7210453944e3800208c226dc84314e51366001851287230e4453a4439822603aa17dc2fb14e50c061808a7280ef044403b402d821e00b20b7c16f14d909a6002826887330e6453a438f871e29d21cac39514e90e4e1c98a74872f0e5c53a413d827a10e20b5c16b14d9056e0ad8a6a82ab0554535415782ae29aa0acc15914d5135e08985fe836706cc53844d5923229d2269c91b14e9134648e8a74899f050452e44bf801229820ebc69114dd06de4898a748307044428c4145801212ca053c1d7014e30c461385e71851029e25f81b7182605140db8c13097e029c0c18c0517da06c423c8165035a063424f81a916fe2a5c5c0414597fe300c0a28182814f2fa40538bea86c7383c1b18e1082a7054c53540b5817202d407e44cd8de614b42d344cb94da04cc0808168899329b407d817702e5131e1b880fc8923002424884b2898b26cc261c993164a262a24fc49f172506de0db8c1a85b30b6476c44c185b23b5a25fc1b7183905960b28bbe88f311e45e744bd8cce29b225dceb5136a3ada160cdc10582370a25cce0f10fa384225bc22d06760caa25ac67f031e0434002810a896334dc0e58d34895b342c6778ce6895737043fa8dc289530c8c553832c82e305c453644a793f627dc54144a586522b54191430d90f221d454142c988c60e42153c331069e0cb2109c42b02420fda0e5c21314e106760fb81e6833706740cd80fc8387022c04987c0835f0c3443e8a728333191c32480fe8313043c26d41638c8618f407f414f85660a9c191414d8ef6267c3e5414794de1a64585869480e729bc4ff86050d2101c66e082c91b85002e25284a7028e05340c08c55029e070c0d7800b00e2058c0c48c37184e30e45f4819900e62fac6148583177901ce5e18bd700e62fac61485af179901ce5f28bd317c62fe46058073183d06be0d78bf30396033460341c3839603340e18c0b1842002c61c44a7825a31fa252cc83192107660968c7c8303076425281b7184206040e18c0c894b30d40db8c1b182630cc6148ab3184d06de0c08c09180e06640c1c15d17dd06060ae81af17e905760db84a5094e06040c1849f02b9129e0b28bc0894b11e45e8449f971e13f45c840079a86001c6a2448d9afa00146bf448b9b161dfc6c644879c86235c72244819d56268c75642d985b23b541fa8ed285b30b6453a447f9dea050477b41c99dfa002477f41c3835e2fe40e4847902c62f520d7c1c308fe05940d7447f88f22f4a23ecd6f0ebe35c20d5c1ab14e111e65e58545179911de08a810a88d70004139846a88e308f417c44518fee1142235c23b0461117e4c98b271319115634b8a6e88a73a2c1ea8e8c88a31ff4086444d821215140d5444b8aba157c07f44498ef6267c4c8444594da26ec13d84450eae110a222c3d70fbd110e13d80fe887f29bc5008692887729bc06180ad0d2502565368669016e0254086443394ea246458d891a885b0b3c36882a0884b20f4539441b8d1e29ba05bca6d073e02dc33442cf8daa1b6412e42cd859e0b34085441999f633f436e8a6e8827279c59589ee836b06d4538440b931a2c4c4ca4405944623cc4f343fd91d223ac07f43f5942229ba1f9c5d501320f862f0810c87af1e343c980fe87a729d4201836f07210f1e1e383c902150f461c1838101f90efe1fe840515010ef6403880d02190eee53988431636211204cc5d5013217421dcc83f14e50ede231836d08b10ed648a8a74852321c41488866876317d42fb8a82875324fc49d8939127a04342f885f315050e9674589411d190e860798298873f1994536415182ae2afc0a841c199f6070467e439d8a46168a1c6c61901fd0e2e2b1889885b33b4c76a82d9140629ca1c4c66d15ea19aa1b1c88b110a04321b0cab702dd0d7e4a1894715050d7615289e686b723dc47a80fe86af1e0c3e14351995e330a017c02f14d50d362f185e505ed0d2e51188290eb20d264388b0310d50d164238a7286871d744df828e8143028404f85a0867f0f5c540433d94da05cc55c816c866b1864495431990060c62199ca2304be24ba190cebf027a3b0218fcac703cd0a4604d8290863b0834154431b9d163a344a5894d02190c662f288dc85d31d7451182e8862f043439f8846862b0c9c56e8322861f378c6fb43099c9e046472843079376265a17fcedf05fd0c0e412882d06450af615e8ee885ff0af477342e785ce29ca17ec93b12722a0a17bca1f142a2a0a179c5d715ea1762124c24905e50bd65258a1f0e262982179c74914e90bc64968b3b1261)) (q (ReplayFast.packedGroup 6 0x75c06485108d3b0944271469b806a00b234cc0930122168234bc0df1255116e22d84588d2b23844f5469393821f8a162c2c5021519ae23a84588c57083431540e5944219aa04dc86701ca21c404d810c8d233a5474b82db1cf239fa233ce7f1d210636233814082bb37bc7018e18819b0574066818c8d1f32a40bf8caa806f29ac0858593006e056a30bc7f30c2d1a2e11f834904e21d4c29c810c8d0f14fc07f463382ce18ca342ca6d0c2624cc06985088d0321ec29c886c8cf739b473f409f94de29cc04f852b087d19e60ec82048cdf32a433f8caa8cdb23f4334409f8146027c26d466b936e0022334c7390a0d199e141827d01f919960c8819301f9082e10581e88cc71f8c58e87e48cbb13c43f1465783ee04740f446559bce37ba329cd5f04923582327c23d01f90f166af87471ac10f0e1e283c28c9b21c404d88668c7327b459e89ea8c6f181c49f81b68c6b033c22a463381fe180426b46319c0e3872317c06900ca021c04a462d842a18ae09b81e48c53014c2cc425384a6138a072c74f10e203943f4462784ba04343a787e88c4b0cec19246238eba26c43f44621835e042a30fc9b9097d0f0e1e18a808c3b1d5439d88e90a0d186e1948ad70649185e30b8b1d09e626ec3f2461789e626ec3f146158a4a060a1a1c4fb0685053612e810d0e820532308c23f021a1d3c43845e989ca1f142f4809315f616a2306c521030518261da80cf09a1180e0f28abf03d5137e26f81888bff176c58185d48bfb267c3a287c301221f2a18bca73048608fc29583168bf713942f085a88bf308fc086873f09fd17de53a899f11be02ba2facafb08a9175e2ef85390bad17ce20182128be329cc3a28a0f077117be29f8182882b10541fb45ed8bc20a8a2f5c645033a29aa1faca1307ea29ca2f4c093012216922eec1d7013e11522e7c5df0a4e169a057ca750b3616fa055c0ab015e03f22e6c9c108561f7a234c19508d1172e4cd899482b729ac0aa8ab502b517262708188824f049c07e45c78fbe1f8c06d809486d70dac1b480fc8b8b19044dd898a8b8714a42ef85a68b83043412e87510fd116fe53a84d109a61d042ddc607021916e626980e3076916be47188e501fd167e39d85068b3b29cc29585110146136a234c0b108d1166e49e893f02190d86536836102d9131e1b784c68b3300c4057811f0059165e07981588b2b08f42714101820210e21bec37f06fa03f22c9c17702f6042a2c8c3750b1f118c22c458d8f6e1ef41da4469841a07dc08e81f087eb0fd42348a748b130a2414580fc8b0f23bc47880fe8b0b23bc2c1c7550a0d151e6f58e048a6f37ac6ff45339b8e376a298c0071b6114be6ce8db0891736746db4217842e122a291cd011a290c6618c8cea896b335467544b199aa33c20ffc1ff198504b60968c9e893f321c64f448d825a326223ecc87193107d60d684b11b9106b6003848d1b65001e23e81ad03ea001c6b3447d88fa367a0d6c49f035a14dc696449f890214cc68b4481890214c46814481863214bc67643198632148c66b431983fe127c66241ff83c207fc65841e1825a078464d412d839e04b46444119915a046418c447f8cee061c25a43218c76239408986190c0a17fa176c82b0a42044429f82ec82bb05742a3418d82ba305c0c68481185d073e0ae81cf08fe306216cc32105b1150619085408a7714ec2a045819d0e3a6a2bfce891d3115f67438e988af3399473b45779cca39d22bace33044115ce7058e228ae33834710455b9c1638822accde31bf1155e6de8dd08aab36fc6e845539b7e374a2a8c2031b51067e690819e8a9f348c0cf454d99f2343a2a5cccb19c1002e0058cbc8a93002c65d4547982e073a0aec54702ba2fc22a3cbed1809072677681c8840b3bac0e441fd9dda3bc20ecceeb1de1029e0538ca28353029c650400b814e002c65341818352322a053c54703b208140fe80a70302314a2a3c1a9191d150e0d48c8c83933bbc0e442bd9dc20af216cced105b1150676782d889833b34260453d9d961302190cea9064114ee753832088f33a9423c44879d4611e2111ce9f044508867208220843338fc10c43099c7a0c242438e4886130c2472a44b19b5e123623e8d9a840735b410142019ad608020fdcd6903f5122e6b281f488fb001c245848d1ac611f46b9448d891a3602245c48b1b1d067e699819e83a734c40e941b19a5e06c210bcd2b0359001e29b8217000e34a42588d38800f001c6a345379a2614ce67f853199d214be66985239982127e65681ff992e07860968c84839f30b40c6412d890204b40ff81e1189a30ac0e7412d825a31da240cc1508ff2fb4600416597020592112cb7f02c9072611281c908fe3bea0e4c1c91e050896112848108fe3be2240c1c91e010c861908ebd09023aca190c3211d8d11e623c8ebb09023ac223cc3211d89088e1118eb909023aba111c3211d85088611084871c9908861848e58843308642438e4a84330c2472b42038406086423e8d7a843312346c442038916365a100c201040611f46bc4203891a361a100c48b1b2907ee0fd820108fa35da100c48d1b0907ee2458d9283eb07d40fd847d1ae907ee2468d8283eb122c6c8419f833e07d42588d4083eb001c6a741d38446074c2588d3e83a7001c6a641b1844206c42588d3c8363001c6a541ad8432) (q (ReplayFast.packedGroup 6 0x1da4746484394de27fc0eb48418ad617220dbc1b716660ed241fc245071d141653a85051632134a41eca6d024205a241dc17d02f22a0241cc867165221a241bc49d026e07c241ac0b103ee0c7e18f81e88e2b09b438a439f94da058c1cf4279905209e2163c881058d20ce3a18224905f08fc086875310e11c5619b832c87fb1c541fe457986f20dec4014503940e140a2a6c54d19e6339a1e2ca7513fe0ed2110ca6f13fe177204ec5a5013a168a0fdc221078906c60d881fa891f029c65c43c5891e15e2101c48f1ce5080610083c5040636aa40ec2011b4d206e1008da4900702f440146fd8dfa29ba3fbc0670fed0ff603083fc8c2b017c30a459f80c2167a37fc6ff14e91c5e2b087168b3b167453746a784fa0b443534009937200222cbc59714d51c6603387188cd31ddc334469f86d21a9a34ec6f30d3d19b63c1866c8c3b1e0c30e45eb8c8217aa234c49908d11616414858484ff09fc34e47218f121c823b4c3db0ed1136e26d8a728e1b1c3453640e5919e039224fc217093d1f0e3a2899f0f8520661bc837b01f9203605f8324901707cc1df480987a2138a34ac81314461a5234ec3790d3908667178218816f29b44d980b68fef1fdc53a4135826a201e029802c900b12642c880bf0c35200e05f80fc8ffb0d4c249832c819702c406547f78b36181c28247f58c0a135a209c8f308251c8627a87208e4b13d439247e78d2e04322e3ca6d0b8e1a923eec8f31362069a2e3c7550b8d1f6e0e586028cd70654335437386e60dd407e45918b1e16441b980fc865f0d541974577817a01da25dc4bb0aed1f660f081ff06a21a3c64947d58faa12e4539472d9c320c263968e2b06111f5e4a98e8c8fab383c1898e1087fb0ff439e85068fa7370456d8dc28f9f2a0420e817d02d91f361d28e7f1cd239b23c3ca6d026e1e1a3e0c33714e50fd61fa8a6e834b26c40d247bf824a04a407e47bd82c6262a30ac2330c291eee6778d048f6f02f42c440098e3a00223d6c9a913720c323d0c823104e03fa3ccca7513fe1bfa3cbc1ed154a0792229c19513cd0cfe7458e8d08a60cfa3caccfb0dae33f23a5c25f0e9503d607a8a6a8ed30f64085894b0ed11e4e2478e708f0f10ac0b447758a5204323b8ca73048a1dc23b9c16105f51dc65398301153a0bea3b7c935161e24ba3b6c6f30a5a168a3b5ca0113e51da6001810c8ecf1d64283476593fe27ca3b1c99f0d791d864df81a68d7f29d407f85870d7d1d6e10d81688e9b23843a5ca2313e51d2647087368e8f1ca4538451f94d6055c07ac0f50a3e29d239bca23054a27ca399c33b05ae186a1fcc3f908291cc66548cab030e063c08543e18bbe0f82397c4fb0ba91b26023810a8d6b15942d3459f8b0e167a2bac8ad116e2a0a2a1ca7314021ad2275c2490d9a141a1a2c9ad0fe2198a112ca73068a13aa0c0c225192a29b45358c830d1e060464e8cb289771b242ba42238976088a184c6c90611085e112854282cb0f1410b4007844a0f140b280071b6d07ee1e281fa890308940b284811a3508061e282008aa30f142a8412d82ca089409640a7844a029a0d6c225078a05940d6453182ca08941e28530863308940b2831883eb059411283c503ea376a246c165044a1232329c165044a120468a41ff844a05940ff41e1844a05940f041cf844a05940e740cd844a0594066454b8016152a29dc4bb0a750b6625d82d88a8312ec2a04479897611e2243c4bb090d15e632985788aef194c2bb42198d920862110c6c91c6a0882396c6531cc1123e3298e62883f159c2b580fe86b322dc26742498e8e0924539421f88f6107c1ac821f091e0512395c5670ad6059a394c10508711c5e3798716826304c409a80fc87c70f8c4d182e08e4f02f405f84c683df07b455781ee8e4b157c32181888e4729cc07f87150e720ee2390c55f0c86172238fc4ad199e336238dc999133a2a0a38cc06909de0fca36bc6db0dae043238bc70f0c821bb2334c7570cd1136e2758b1709b51c5640f882101fd1a564fe86948e1b05ac56181728e1713ec4df87de8e0f09cc13b80fc8b8b294c2e242e794e60cec17345e79852179c613470597d215945f5422b893a08aa37fc8e10b36134a37bc1370deb08340f646ef918a2262373ca6d041a1b8e08381708dbf36646d046dd8332262a366c7770efa03fa209c4a30932104a076c0ed01ee24ca363c77b132115264cf89948353234c4628314801708942a481a919261b2c363800a835306a400546cb8d1e3202329ce5b12023972112cc49044a312462580f514d5089653a851f189505960b284e704490f161e2865314e51b2671c88b91c6d1b1e0c080a68bf317e453946c5825610841fb4625816218922cbc1770b2d10d621a842313291b0e399874d0a0d1a5e34b89328d8329d430386bf8e760ed230fca4d0c3d0956271869d04aa26ec3ef46bd94ea04342df874101ce1f2a35dc5e109ca17ec35ccafb0b491ade2f185e515051ad653987470a5a0ee21a2cafd0689171e53689bb09f6058c2e346b394ea29bc033806b0c0e16fc06a84548d63108c1fb46af930e26044f346ad8eba24da355c9a501e224d2354c6f90df60a82353c23d0d391a964dd84fb0fbd1a8e273802d025229aa350ca6d00a629b42188107026a05a2319c0ff02c6182c319469f8dfa07a408e8a6a8193) (ReplayFast.packedGroup 6 0x1a5453a482f8dee29c23ecc0b1008a29d45378a0f0a5a15943e485e10bbe17da3bac3dd07d602c40228a7514de14b42b281c70de6210c07a87d8898329d446f8a0f0a5a1c5c379896b0f9219fc1f042ff85b2130417f474d933e1dec4cb474790261d3225fc8d5097d1c662eb810c8e0b04542c946ff8e8a0ee22e3ca6f14da181c30980b70a16072c06885c703d91a4e53a806700d6181c37f467f94ea1d0c097467790661dd22f8c73d0771176e06f88388b8f1bf420d45b18cee19fc086445b87c21c6427784419606176a1cdc3d7073510e667d8d04873729b427d88d10132171a022c81314de28040228a230c710b264588722833b16a42738152808b01140ca8a70808b0114479870507ca0f741f583e713620674416844105a60b24511844110ae02fc401839b111d0b260f38a6f0dfa280429688b10be2242a0cec3e70e0a16c4537852d14020fac0f386fd033a011447983e507ba204c5118a71063a29b4458845b0e42230c176829f02c618cc07f84e503ae1dd430c851d01ea0b221cdc0ef08720e6c0848ae9126519b64a0810c8b631c140588565008a23cc1f38813144629bc500852d11621aec0d285b111a210ec1db882e88b7204c3ac866c84ab11b422d404584aa0654538402f805e011212ac70507d60f9c458877b0d260f941f588f1084629b43bd83e507d20fac27d82550e8d1a4e0ce81e714de1bf4296894f105a0b4c349494f94de14b44588a6f0ef60f9c4098a7108ea0edc349425591a20952478c8570e8d081e0f9820703d914c6298848e91df020c2d048398fca2bdc3f4420983e608240f645c989ee17222d8c77b01620f9c4d88a330eba234441c8a710a7e14e42d8875d0ef61c84459835b04ba184c12b45b194da1bdc2e686fd0b621ad23fdc70915051a4e2118a6d1402234427d829f07721e9c3494747900603bc3a346798ff60432105c1f304150bfe15e82ff0cf114f629e82fe8e0b29bc4098a5314021c123ecc52d129e054a382c8f30e091cde52989810c92191c39b4705944627ca299ccbf0e0a1f62247c8ef0a65001e65f8705091e001a240c705197e12022acc8ef0ab10c3e477830e825b1c1409645318e0a32fc29843198e0a32fc18c448d8e0a1232329c705197e194a0ffc705197e07fa066c70501990d4665f83508a9732fc2a5400b997e002c6658ce2857b23c415e42ff91e20bfa4adc8ef1bbd255e65f8cc892ab32fc663495391de3782183c641133e294c473877b060d25460cc8996929f22c44a3c4e70b45250e45885f092831d442e08af70fc924a62da85b70fbd249e12e8662924b2344490c4f70fbd247e27284d88a2b051c28a442d8eba24d2131c42d04c60a82022c045005924760648242923713d41cf4919864a2aac196491789ee23442e6491586aa02ec19149138c260354449490f8c2624fc449468181de10e228ac5110a2a0fd4340490d806a02e20fac1f50836033c056889292170e4407a81d68d4b234435244e994b215bc37641f58186035449841ad997e23bc38281ad0a661f4c0fa43c58c0a0f12262c8f30989137e27484de921313f40b44905933e239c4c647d38fa636b2478cedb14663b72477cdd511de375440b8dd691df29cc16b8dd6895b33d425648ed94de1fb43f9825d0a4e0a8e15187c891cb294c47989ee8f93169c57985aa8c6b035431a41bf837e29c20e1c1c301262c943e448dd8c8a048c53642a383ae0a8c288410181de040238fcce719e61c7a46dc4a3093227c23c8c7931d051e2e3c5879101fd235e32084c4825f29d449e84d0824f04bc09345238a460592466ca75048e118c1cc40db81b6039c3b741bb99f606ec67e47bb837e333c67e8cd90f7503a610780bb0c05037606e80e90edd231e1958ad90651230e3a9876f01d20d2230fc8cd0c3d22fe1eb86628f8320b441288130f820caa45ec8a311720cb20f0c7051826179c0f041cf8e0a073a45dccdb19de218a45bc0d901c61dba459c4fb11a21faa457ca73116214b421248a98f061e2407f48a594ea267c26841cf8bce073a44ec9b311be264244dc32d155e0caa44bc79d0f3e168a44ac64709ad224e4988b2112650a1e53a810b048a0a1a448c1b11a0a3462227c457089e079a447c24d08822236077839080670be40198300911329cc2968888820b04141d841b1891e06c20b2c48f02c9074e24781d28a9f123c2a7419f891e067a0d6c48f035914c6247853083eb123c0fa488994e628041dc48838f4a141a349c4210d25220647989b1132919c6263840107ed182e44b80c10649118610681e4817302e4027802c84af095c0d240c78c16135c0638670828311840a047bd93761ef243ec5050b72035408643c1820e0f02437ca01102627aa435c5610de61bb236bc6d714dd219653686130ce61422400cdc11002370a431cd07199e12d23b4c92b166624b2162ce8b1d1a25343b440719b82370c03882c48e9b27f43a6468181ea0e422fcc06900da17e2308c6810c211dd63ba8a7290bf00fc1cc45d18a7e1742417ca73048614a441747758eea090a419ca7310ee20ca42cc59b0ea624d242bc01700220932428c13906390ef66e083bd1b85213e41689e690970fd423189ee908f29b410681370509123e69386fd1a49029e24780a7108a3272053c0a7196d21166548cab192a2b1464947699d16)))) (q (q (ReplayFast.packedGroup 6 0xd542eb49b7846626da42fc85f072112461a98473092126ae0e589aa9397286c35b46eb907605c2055c0ab064910b6471842c8a2b280418b44b3847e145408643cf94021baa1e6c137079904ce09980fd00a60a121e6c49d07ed0cae1e783cd150102d605a832a843b11ec10e84b28437086c1424133827604ca4d5c1090cb205a23ebc7d71d15265629f886692bb29c423a81070355255e203821292ab097c3b34133826603f24a8c77b133e237c4a8466991f219a2375c9ed167627a229bc81b0a6d1ba637486eb131522be27285e10b491db62b5876c911305fc26c401b89ca169200cc01b0031007659488ae8033006400e80368caf37342ac45498ef61522247c0b10cad0ef66d684ab091d01c6038811507790b7611682dc8cfb08fc33e830c8e6f2654170864302cd07f64588888839307f40e444e98de613a2064c0c914dd0d0e46883428e171d74468870a8363339c0d844f989f22102336c25d0cd914ae295873688b7019c22d495384ba170427882608e7b200c18e46f18de2169a33ac12b1069140e50d85028cdf20746dc40c98a5a1bcc06444f384ba189c27986628a5314a443d88488b5f03fc2d78605076910b639e8766840b288c21641d983b2081221cc66f087119ce339867515051db645884e10ed90cbe136832e8b0723a42c148a1819a11f229bcdb9088b37343fb42df9bf614da16ec3371231023616e82df1006111203bc08d00ed1bd608e86f490c719f426c482f9b32122a3ddce091c39062e654818b1955122e24584ab12b519be6738a710cde1eec43145c992ba32a215dc8a105750ff602e806307f9154647b882e84031df42af85c8833f067c100454f8a9e154215ec19f0aa107f615e81fc83b30af40ec455992a61562465c9531be91fde4a98df2814f029c4ab46ff996a2552353c6ff14e5160e40885828bf301bc2fc425788ea095a305c4a30c15187e03587f68c2b016430a44eb80c2018c275459f80ba167a2ddc3650242100c35844c186ea16ea0e1c4c114e5022e38e861e804b022c0e140238046234c01288cb06290da61b486a682cb26ac0b249b786b626da4e4c3d90b250e561ca8a74938f0b4c19d861a921b183c44980cf1129194e49f860f1125092e12584e2823f09dc08f444d912624d4519844c8683194c0b2411f823e24320d9c2df138d00a60d5802903650aee1a082bb064d271e12683730b7522ee67388ba938b186415649c39bf6380a1cdca6d0e1e0e6a22dc06908b5120616981a2836312040d849c1918a188a34ac75d0d2926e603a80fe8883186428e43f387c211041f949b791521dd407f49b58e3a12fa1a8c351096126b610781950c0526ae6678652934f0b4c38a438b94a21e14464838a85ff12644d34223890e088c17f499187ae26424d4c78f1321269e0ca80e8933314fc17949918eba1a924c7c6190895262630c87f482b3056454a8156830306044aa459d845e03242ce4981866e0caa1acca4113421bec1ac497f8e0e1a6a4bec3e1089616a23ddc351000a1eec398454991ce15221c9ca7507322ad41c9443f87ea143a080c11b0201098e53782630d52144221dca6f140210ec49980cf01aa10fa4bbc6b70f9111de7458e8d06360f6c1ec84768ea3267c44e45db8ea2176c49a46b58c061bf435a44458f7e079a1cfc39f12ee11123ecc93d0ea224d22ddc11b0fb110ce2dd843282bb0574184466f99ce3414431866f0f2925e61ec83989003080c7414395872a2b941c7446b86e611aa33ccdc11b86200433c497782c625ce3ab870a8cdf19bc1a84945928a1ada4b7c3e105e5034606885a292d336d44ad45db81ce176a4b3c16712cb058c26141d39a3a074a4b0ccb312a9257e092810492bb11fc655495b9b96256a4a7cdef1c05250e4c88b15132920ce3bd883292830d4466d493186a212d2492cda31b69110e536816308850e7e3c68a6d07ae18641cf49179b96256c6f746ff93fa1bfa17bc2f713e516c66548cab0e6204542d8490b9a3206c2478c8df0a911f9e34287e6911f0f641ed810a9087237c22447c589ca1f12419c8df106626c458a8548906726c4224482f8c02183c44a47d9832e04023b5c2cf04c5174653a8745133e283c1da439b94da0e6c27d88d10ba114be4798a5314461daa247c52f091d1dd639c876681c7038c06c89308e6f21ec26d469587ae2492316c75d07ae245a0dfccfb037e33f2022c04514d516762ce810c8c2304240da45ed91a2184228ac75306910fae05d862c87bb184c4a68892825f252c25740d18116169a022c12f0e6e0f9c06883eb14e20c7c37e804514ea1a542ae844b0abe0f5c3aa83fc825f204c02280d114e21cdc1f383eb063e29bc29686fd14ea210c1ee83e50a2a20d43e48a7513fa239c2f68743025e25ac4ce8999069a27ca39bca53008a29d44fe88e713621cdc3a6469594de14b403945c79172228419243279172228419345838e7a160a260c52d128503460228a7514e203440ca869481a3011453a8a6f141e0344034806d0bed0346022856514de1dd453680b101a213041f583e70176171c37e81ed039613ec46883f28b8f29d44738a6f141e14b42b287c907c219fc4b5874681a329b453a8a6f141e14b41f583e71362184c3498607019225bc21f86f30b8e034457a85088eeb29c41f380450eea1f6437e882f032a) (ReplayFast.packedGroup 6 0x1d7441280a1093a26c409b840d11a217343558205018a188c12e811507ca204c539820d0c5a149c0218e9d102629cc59788f3034a26c410280c50ef62344311825d0a4e20a44158a7114da175c3ae8137081a17343558429041a18b45358809027e08d45208a4913a6098a11ac74d14ea11943e84043864a02fc1008539054a044c05289ed14d6164c11a84e30526010c051843f06011aae05489b88c5b3a74536813702e205cc27e88d10eba1732050c829102620b44128b2f105629bc0508a6a8a1b13f414240a18332294c5388a6d0c5a0284106850d14e23a745368121050a13f40cc8a5314e61aac473874d13611aae53a884b1082059a286c50d11ce1d344d8450d94e23a745368121050a13f40bb817b0ef629cc53a840306ca0a1c08a89b10cc609742a8884101fd028653681990bae29cc47989b1034a08143ae89b11d3a29b4090877b041a028419d86aa81431bcc0628e9d14a61dec47989b1132e1d7441f857b083e029441e877b1d3a0fa41f382eb0352188c3d7825d0a4e0284286483d907a13f4331828f04ba233c2938264907f1dec32988d10c45202619c833110750f0e19c833107851f4653a875d136229b40bd8e9d02421dec31187df04ba13f408a81690b26223c1f287ab848a0e4a355c0b1118e234c3ef84fd02d20fa41f383248ca71ebc12e87ab013918b674e8a6d0242175c3bd875d041a05c40b984fd11a217322ebce9d0212041c15689710349011e447883f021500fe53885d714da08342eb8a6b105220ac023803f104a204c597882d14da3a7420380ff11ce09d453983370456226c51886951d3a0694159862c8c4338443ea86208c5b04243c3458d90ba21842ec4047905220ac01f804714a626c44a84047902629cc4128e9d105a08ac08988030472175c53680bd017e00fc4738275165e011c4bd8987015229ac2038a3114de1da44ff875f0ca5011e4098a73104a3a744168275066e226c4698a710bae0e64597803f0c5a011c4738a6f13fe181428e86ab032a27bc5208a4912d616e426980c50fa21be457d89391246163429c82c710d11636086858d0bf51f4626985b9140a163445746ab94de18144ff8a731d3a29b4106813704ea0e6424e88e703da1bf422a85dd133e16345164653901227ba316ca731d3a159411545d78bae044c01f88e7146e209474e8275102629cc19b8b2f105a08ac44d80c11006234c3168a1f066a01a44d98861121e25ba316c82d102629cc4128e9d04ea28dc414882b0bae08ac06083371136234c02d89bb09f618b432984fb0bc21764430828e8ca7035c3198a6e8c5b1d3c14745d7905220ac39080fe80d301b403489b310b1035e1f0810d0a721762023c04714da204c4168825165e29cc74e8275045602fc05e8721054a044c07e8a2f0ebe0cd4118877b0d49011e409882d104a20ac74e840104ea29cc06b805b021e08ac05e84c7008d035e409803f146e2094597882d054a1dec0898a731d3a10044738275066e127411580bf017a030444d8137145e28c426388d307ee1d7c4d8842b0ed224d42e686530bb602a405289071272240c278810d132e14e42eb8a411492035a312c55f108216d43e44399893a189201fca37104a3a7413a881314e60cdc597882d14ea100411580bf017a030444d84c711a623cc01f8a411492274c4c2897507323a7401f8985105a20944098a73045629d45978721054a044c51788030ebe1a9450f8334873329b451883cd0856188c48485db010e1f4435581a5040a13dc06282a5021a029429c85d701af0a4c16380a301ae1152023ce9d079a18b201fc81314e6209453a8e9d105a08ac13a88f3066e226c46980bf017a131c1238401165e212c1c88301073200cc01f8047021628ec14a803914d528ee16682270ef6188a51cce9d07da0dc41b780aa946f209474e8275102629cc19b882d093a246251ac9ff13dd28c609b849d0af21ac206fc5e107c2177c06f85be940705d40a48a02945f1edc05e80bf1006131c2ca4915893a24524e7ca7506ca0f0c14c492786ca127414089ce922b0a0448a47c59376249a03eca73067601f417c414d84ba1dec3e2814c945b29d430289ff0d7621f2514c6bb02191f1e57987c6944f03d414c48418f1206644204a25841e19940f24a1f847209fa34ac9b10d2902d61aa80b4943b26ac0b5cabd02d5286e0848168943327fc4f54809901203f20bac0fd0262014c0ba423184a208c228bc5170b5616940b088b905f123de4cf840a866b23dc4d98334942f1cec3b34a158162271a509c8a30d7528464df88b2941b12e46f34a0990e6242a503c75f0b2927c60bb80fb02e1223653a84030e23223453a470194da048421589f0861b1c04388830c884326c4210842b125618645364a058bba18d40864a038262201a375ca6d023a1baa4fec77f0f0a0c5245dc565064521ce0e78217193a258445d4529916214a21a0cce7068114d6468853910e505660ac8a6a873b22c41ce43bd9b320ef20c1c53503051cc63988a6a93f32944412840493eb1dec4d889088717228c412838a93e305ec026836093db200c332846092131d7446887de881b29b4468820d12121f7a0c6c40d0319279624484931501277e169884e93b71dec4d184031101143e53789ff0a1d276610786650c05274620386c4939f100c36249cd91a6)) (q (ReplayFast.packedGroup 6 0x8f41e9443d87ea10f44f744ed8fe61972098c131063906262768188840b26c410245cb91e626c44c545b591e626c436e43ad875a05a2184ca2313cd0b7e18482df1c3516be0ac852704b9160e3c685828b1b29d408583c70f5513de47e816709ee12a217ac9bd05e9008e27e80230fbd0bd646c82f48a6729b421186e282b31f1c3e540f394d603cc0bb81588a5f0a94202452b82421ac228fc53314d5146e37e86f303cd011e0238a74826704cc53644f98b5e29d20ffc1ff10e5138e0ff8a0889bf01844aa408d95be0232265c0590d2912a602c88408437086c536443f91c6285a1f5c63f09f10f2e1378956879318dc53a43c38a5629ca0fec1fd14e50e66408877486ff204c297419786fe065c394426b93de2cbc4f4423184d608c21bcc63b046d0dc6141862886bb207c334435993f60d62181c8b907910bde3108e0e859f0654103402180ba018c511835c803f008400f8730854329b408e86e68513178c3784287934a172a0cec5a70dfa067211ac59302b1087e4d8874c841f26c44a8420b894e0bda0f4c8e711ed060e28d8182837b29d447089ff015d045e08b8362836b288c438417584a60cd20b6c8d109f6035c3a787ed1165057e1f0858c823321fc4608118805f00bc53540c189ca061426c40ab94a61c5a01fc3cb144d00be060805b007e20a44158813105a2cbc4128a7102c6044c47f80ab021e29bc3198e9d0ef626ec539802f1d3a209453880ab007e03044148813105a20ac02d8113021e29bc48a80bb041e04ac24e8633043e1dec4dd8a7314a6274c07481e90416064c37e81f90b12234448c84f30662149c2ee807301ea29d420189ce805f1d344cb8a751346212c38b8a7506ca0e8448a80bb0256127410f80e90416064c2c488d1123213cc1e1811507260a1c11e802f1449043e4dd89c481571d7401f8b2f11a2002427d80c111fe1dec4dd80ab105220ac0b18e9d066a0a3c45987ed124e29d43a68a4113a6037c38482a114de0b3c30285f50a1d037e15b85390129030601f88291056058c10080fe8157030405580e50ef600fc4dd8a71041a3a7424e88291056058c10084fb11a21a9415281670cc62184426874f056e02ec53780c70d3a1f141f0852704ca140434483590ed502ae0608a71041a209474e849d024220a4415803f02c620b4140842b122a1c841528167022602ac083892714ea267c53786330a3a27fc302865b076a16e41f982490ac2159413f831f0c5627b40c98807029205d2055c03f1d3a20b441289150e420a9406080ab14e2204c539882b165e20a419a86190ebe21744308753056e13f42778a6f02261c8474e8281041a127409081630c6614741f0810d14ea0bcc29385f3145e15841b7869d05d627b4351829e818300fc33086591d3a127409088291056058c53882ad04021c3c152811314de147453a85bb05120a2c4f640ab94e220944098a73105a3a741068399016207dc41b828905161992021c49d0ce900fe4798e9d093a00fc5378b2f14a63a745368043104a0a04535882d102629cc538882b1052066406080df054a02ac53a810f13de100c029805509fa04842f980a10aa2057c19d8a3882bf1584379816d017a04240af82eb09ae147c346894682db20b4412881314e60a041538a710e0229b4090842b0ac208341cc80bd032627c40b8861b06060bac19c88d306a61aec41d80d7000a042c0de80890369043e24a80ea8157044c5298e9d050229b44cf89ff0fea18144f7849501d6042427e8a6d024210ac26983b50b720314124810f05020cec25480ab05560e04271410f8ac21bcc1f0820d0f9205c4293817f021a139445787a309b103ae1b685f281bf13f442040c1807e29bc74e8a6d14d6048441588290332294c021842b104a0a04538881314e62cbc41685610de621ac106871313560a14265849d0732030474e819914a61bcc24e886b0ac20a04087878909c2210431284df0b6a149c2d282eb017a028453a89ff0bed030615284d70a3a154453a85f306de0db440189ef05d627ec34689f70d76173c3e4810d0d6e269434b40a1898e17ca01fca6b105220ac01f80ff021e3a744168825008624542258a6d14e2083409b842b165e29bc0608a7511ce267c4ff820112f6261c03a89ef0142083409b849d050221440ca80bd01be07ba050c1710dce042405040df87a2052c10940c1893a0a0453680c106e217ca050c9ff165e1da434980df0b1900fe4128a71008600fc416881314e62cbc0898e9d05020e64536820d122a12743bd85d711a21e1c27e82b3029e0abc45d88bd145e028453740c194da083409b849d08560a042f9836f13da200c4038053063e05240b640a194ea267c47f85e913fe18142dc80d70d25010e5368a71165e3a743bd85d701421274106862d0086211c27e80eb11a210fc47f80c11d3a04dc24e83eb009e02ec332831f06f21ac40a58a6a818329ac2dd817f14de29d44cf89ff0c0a16e426980c10d66035420640c194de0f8411a869d0182035c2728262887f20a441580ff0d29103657d850e84c71fcc26c423594de27fc1108a0504ba247a075c20d1d3a04dc24e828905160fbc33289ed03de03ac0a18a6a80873a7453680a1026e1274538882b1052010c144828b13da044c34a80fe808729bc414882b165e23cc0d2877b1d3a29c44168a6d0bae) (q (ReplayFast.packedGroup 6 0x9e0138a6a807b09bc01e402380a6008a0d8c1ff0361137e47d85cc843f2094316411b91be087a081c11b0205104602e84de868f0d1c20841db9192076a097ca4f025d0e663c183988997016c26544a980ba12a2216c81108590fae3be83ea8b5b019c2d6465d91921e8444c443f8f02208c21f46558ef21bba31fc07d01f915562a685548b8b1dec2e245a583ee16920cfc1d3033d15562aa819e889326ec224461f819a085a295c3770a5506d63ae81b4876326c4478410382060ec22e6c6190ec115de04088ee84f729b40e5810914390216536827b0c32142404287e68907108407f409b810e026a23dc55101fd0ca624183390651049e08486808113049c2e6407b80f6022416a81930aed051623d814489bf018c15284de8c2329d44ff88e1037a043458c861e810f021c3ef41a3846614a2009c013001a08b40d144d394da015421884d2878b092411e83c48bdf0f1445445d58d7606f22e1ca2314310c2e3bf828104ba188a182c30b060a20ea2dbc275092a0fda0c4c4dd03110416332810501f916a635c85a88b67076425081c88b5b01bc36b40778cca01da0b5c16b02d11696095831e8af70b1c28045558e3e074a07dca6d023a03ea1abc99f0e760d5a2a9c783087d14fe06980c50a1514d643d85348a3b22e430d451781f629b204ec09d0b35121653a88b10e8a170c457860902190f161e28a74822f045c17b441183f21214208814089ef154c2aa87d31b7113ae3ae8a1088fb073c23e41e3820e078a26bc77b09e513563bd862689a729b4083875a89a329d43a0893d02d910e621c890a897f32744b0416d82da29d21e9c1130a3a135c07e8a6b01ea0f4a238c1950de91156529843791e6235a1d6ca23102627ca0dbc1b714e90eae4978b3912590e6e53a860701aa1b54367871b09a50d36384871d15050c4e6d684ab12d10bee29685ac83d30f840f442f987560eb20bbca7511be166c0868741114903ee07d81770c4909863bd8952849713c413041ab94e2041c4ae81ab1466279a107ca53005629d446f824b105620a4107424b944600ac53a876514dd07a637980c681cf039c0ac41e383c629b2043c0870fd1078e218816883bf12e432a41db904e26520ebc3530dd507464688622838f11cc21b8144834322a40f4416d89a22c2c26a415f8ea6057a097ca2b0e2626bc25f402b817a00ac48080bf098e294c097882b105206644d884c2825f294c1b98901061103be4d9890e812f178427285168083269449a402b94a60bd40d080b1017a00ac3bf857b14d6010407a80ef14de162409786f306b2220404b899b0f92075c4fb86b6808329ac4ed81db005602f40b681a101621dfc2bd804114d61dfc3858a6d0cb901064018589025e01042e588811066208404b88f31342266c1c886e114e61f241a6884a82db1dfc0b641a1805602f43bf81db02da076c0158a2306861d744688a6d10ce14fc097847114d505b614086670b9619045358a6d0cb9054e47c875709d504be05e877f1006162400085b4818f149c3e4402794da05ec0ad8027067900ae01580bb017e175453981db0af6074427b80c7034204bc11682010af6076c2ea80b103a200ac0f181a1100629cc2ca875f047a0004529815311a21dec27b819901fe071c0b6816114de0be4535852711721aec4d884c30c4e16ec486416d800206643bd8a530dda1f2449489b0818f1dec536839b0e1e190430b89bb09f6031c0b641d185da29ba0e3c6f314dd068632e8a6a82ab23fc0b382a50bdd054e07c8a6f05da059a097c1db033229ac000865d100503e61fa846304d500ae0158a6e807b100421583f6805700ac0558a6d0de603e452985d514e6078c0ef857b038e02fc05887c902c21484293803d015629b40ed8a6b0cb900f61168a23100623cc22a8001047a092c129884b1172066417d8517115e139c2708a6b02b603fc2f985930aa22634189810d0f361e7c0d0812f072500ae0558a6d0de603e452985d503b615ec53580b10f9205842d286f30af603e40ed85d514e602c43e4852102c202fc0ef81c7134602ac536859714d6294c0e884e709c2054c0aa816701ea03bc0bd822d1446200c4258001047a092c17d80ff021600f40158611112916962d288b908aa1972238c10114e1115605f8a73045a288c40188f3109611c207cca6b14de23cc511863f1346294c2ea8a7303b602ac4258a6d133626844cf8669100608f41c880f50de617942f18a530002198412982ed033221ac38985b30b6e129c541829301f21152334c10114e1198642b884e8cbb0404538463f8c7e29ac52981e311e619740558a6e8cbb29b42f98993136118fe53581db0c8219243238a6d14de0bb407f800110060404538463b84be0c2231bc401008a0fda2eaca6f06fd030e27087c2815b02b4061447f81fe1b341f541bf995632a467d8cfd037e1b6c23f421b8ec629d209dca75048a25e2061c0c308a9026604c85d501260432001c1bf0005013e536813b009e086a0ddc2d30b1d000e3ca8a71000606ec08544918422109c248462d90261ccc539462991a21d74326886704ba14fc3668a10873323d41cc462594da05c454d81728b1b239c2c6462193621f622fac36300060bda2c3c5870b1b27fc13543a1874216322f4c275079909863f982608baf0e0c12645cd81fa131c34043d394ea) (ReplayFast.packedGroup 6 0x182435e4131881e04c2189cd990625189e276862687671fcc1d9465d91a20a3a32dc7f30ed60ecc29381468c7f1d543f541db9446076a31dc4df08fd0e9e5298495074d1856136898086eb0dd453a45678ace185230fc663136117a650080c8876729d42cd83b304b914de20085e8886736646d684ab0a6d0c4e6d08312884b13f427d8284870f29d4507867f0b3610ca1c2c743084907a62b0806b03d108d61c383850469170e33086d50cd10b9632082e48b5b33ec67e85250db619b2025c04b067913a66d6866f09d115ae3f2893512560314329429589320a52298c4ab0a61149667e85ad19f513a625584448547108c151442f885e05aa151c37705451166236845886970d9c0dd43298a4a205426d42dd8a0a16e450242a382421b8214ac36705b907c6511886e80370dfc00d41c791c20a942e1411b8b260c42057c3510a3d01d6451851c8037006c5298075093a0206202877b105607c203ac49900370bb4040801b13fe288c472401b810229cc03a801b1066017437981c70529006e00d88330236008c0cc401b91be158416986f3041e285428e801b0de6267c4ff84d10546149c057432594a616320f4c06d03d10c4627e81090cb61c32040c05d0de60c44379805d14ea02040e382948623294c479802103321584376429594a615840118294838f15840e38a5311e6008414ac1990dd9071e0758a6a81031dec0f88a7114ea02043bd89b114d61bcc0e3856b06b61ba20f8ca5311e600842da41c78ef626c43ae8469144623cc2f189430ca620e2040c05d052a017437980810c8e158452986ec810329cc03a8a6b08c60b4c02e84fd11520c4456b856111e62854107811d041a186c19481f1066207cc0e38080862322a4539846305a601d4535805d09fa15841538a15041e047410688f3062a0c940f88353067207cc040429594a623cc010819910d5020609786f3023a29cc1ac8a5301561bb414387cf033204fc1a5841112ee0c44124877280eb01742b78a59052a13a403a80808c23019c03580ae83e306540f8419b99ce066a2f1c75d136224d406281a488f711ec08645c18932083c2404507815a177408641f1841a083c0f842958c8e13a2075c281092a03aa02ec05d093a1b942f1422794ea29cc231840f048e0cdc180850704da217c113868100720a52146c63b051a02a415243e98c8e14ba02ec6e500b909ee7458e8d0fae25642ba405d84f629cc4588a730a5a1bcc50088130ac20172109c281042509ee13d8a750237294c08d427b94d6178c27e865f14460fa41b2890107ca09ec0d243e989fa197c2f18a6b0242100c0e58a53041e1b241f4828514e10fa6201877b0396288c3ae811b136223cc156893501f2042413d80c502761c341f485930352045404385c08bc71dec52985ca85bb0b4c231866a802f005c00a870705b916664ad86688b0b15bc2c2406194e6204c030458594ae0bea28cc8a30f0a1972283c24708c600ca02ec05d12390ebe6d08506833725040cd408381060eba1cbc3a3072d0c8e083843102d500ae01583228247048c09085ca8a2b0a0405045078c5a19d2040c7a10ca90176041808100b9006e041801a86eb0dd438843b38c0e14121d7c0810b550e9e4708a34860329cc1238463060101be033806b00de1842197c3af076605aa18bc7770b090bee412865485eb268c201840a85d7187c145cbff0a31082e1698337065d066e677851e82a7203c18b4131848e0a52030c51514e5017637982fa807b0db401e402d826e1ac2011c35d14e60b4c3bb806114ea0db435c8757092a01740318a6b024226c441c8023026229ac02e8063054a00b2098c13114d629d41ae8a7308c60b4c1b6800102a6017403182a482a7054c446863e82630a943f687f314ea0d7453984630eee23e43ab80010a0e054c3d187a7072629bc098829f0a4e04344a6819b08b228cc1d389348263066c28d402d94ea0d74539846306da00040a9888d1005008e4d8835d14e60b4c3bb8757092a0004007828b00461664401849506ba29cc3bb8757004600343f887ef0242000402e8063005a0bac2738a7102620a9452982f50ac223e453783590b52178c105465591461952030c06100c61b342c246b980c229b40318990893f179c24f43c188460f022c2c73b0b091a9e45886a68a33304c28c86b88dc3101c2db46dd8cae1b542ac46d79906073a30fcc930c3d19d622286750dab1f4c6da46cf94de29cc2968a0109ca1672164c4e105910d860a483608d930a0421583cc83cb072c38781e48d73320c10b4697892e0db41fb41cf839e258437f884508f905ae0b58a6c8a3f333c28f8ce71261123660985e709191a5615283088cfb24c4365849e8483090418282688ce721e4339867c80b301643c589208d1312d438f4681919a217c36442c9859229ca066c0cd12c21bfc42288a08c3f187c64e86ff1906228200ec01d14e515566418216803b1d14507801d0385152e2a58554833f002c25a854d0e3e067a096c61f025919d66e787f68cd3373c46545599b9e1562330cdcd119513de40e84f68c5b20746dd45cd903613da28fcd071215029e0538cdc896b029c66f400b814e002a258c51f0961127e28f84b4842f147c66d41cf839e127a0ffc1cf042d0336066849e80bf29b402d806300be26cc22141058f7e041203bc00d00ed))))) (q (q (q (ReplayFast.packedGroup 6 0x29d405f859108da11cc1b98139041a07bc14a8463020208240fc873d0cce000411e82a702c60e4c129883b150218941ea8109075502d6473899f08be29ac0158a6f14e202d4536813907160bb410681ef0dfa1264428856513fe239c4cf80b914da04e410681ef03f212641048851017e02f453982d309820dcc2c882550e7a199c2398595054e0abc33640b980de13441f087c90a4e05dc35d80b90f061e243ce84f88173267c44040b58c7a0bb40d0407785a620ec0a182a7032e199a02ec3690206200a015ca6f005602ac536402b94de00ac5378a73017201dc538402b85da21ac02e84a902ce130c4d8400581f6083c30d83390662001408c875302162a0c1af807b027e0ccc333810903ae00aa03bca7514d6130446e86490c8e0a941ac82d30de615841768519033222a40b380010dca0a5400d874b025e0a1c4fb86b712ee17fc05a816100ed02e6324864713fe1d2205ac6670f92148407f800101fa02d405c88b909ce16a216fc54705bd119e4e18672840737ec2b9416f874a39e43c88e950ae21cb425d820308cd01360268a6c80b729cc409805a818722c447488eb01fe22a4061404d82f601340b7421385020a9c1df821285d7179c6098bff19b203341754467844639b4233429787020e0c1f78803052d16ce1c08383100617ea233ce79074a119a1ffc3ff0b6519361f089490c9919d65ff8c13086a19f21d0ce69063619e41d0464d928a0f8230ac82b13cd00de734803714e90a46326829104ba13c43f542638bc213c4131424d854a18a2014ca71020e083423a8028846302fc401824d046117ee140849d062900fe2518a51007d0b9e17b82e6897304741368053017e1a6a162ce690ae612ec73c8a75058a37bc3188e030971170e2fd810c8b670ce40a045319bf639e470186730a6116ae1aa86148a27029c00542bf8c9e144a01cc2bf007115fe6f38e6914ea1534746894d07b617d42b884bb1cd229d43dd85470973086439687911cda16043488686858b39e47348a751c1e38443ea84b911160b146f386ee8a6339a410c8791097629d435c86db00d60b1225bc0bb06aa0c52179c53905e5127e2e181df8ae61ae401981df0c61123e0d685468577273415d420b8176082a246c8c110d911a67018468835b2ffc0d64039807204c20d6cc1303590b9e2b8872d09760b9a234c673043239a453a8e7900663a2c3c883dd0db510d65ff848c8743111435e43718cae1b7416086de856f320c1b840d7821a035c29c85650fb60ada173ce6d05cd03ce47984df1446178c079855d13210dc65ff849e835b179c0d642158e5a39b4340821506e21a9a049c0930b550dc674a83a485cf1a0416cc2030d9508d66d68530842b19fc1d2415b8bbe1f22079c4fb11e626ec26f8a230eba23444c887e11332036c1f040cb9cd229d473686810d22121c29e82d90b6501fe13a848080fb137c297404394a6101201fce250d7100ee01f86ac806f15c439684bb0ce900ce6fd85731c0619cc35c4031843207ec10188010a763a542bf85b280331bfc00c8a7511ce27fc10a826a803311a4538820d14d607dc08e81ef00320dc433280010322064c33386ff11e6010c05882150e26288c0f88309109e29cc415869f096e26c40d282b10566259450d40198dfe23cc2348a71041a29ac0fb811d03de064441a8215144607c4427843d14e60cec00c807f0061006637f88f314d607c45388469023a0854184882b00860084539877b0f7a26c42e5858d106a288c427849309120064265828c806307dc1738033007600c4065401981f204740fb8019046a268c07983a1006e01f43b8803102b508d608e843501f21b9c3668592842b11a4538820d14d6128c247407d94e608d403e404b82f608540254733893a16ea398c2ed0e42059a313c8d10c4d1c5e3c886da828b0d4c24981448013288400446db8b021ac429d8e8b1d1a07641ed86db0a791c4e4128a5111e60c22343c53b0d0d1c4629e81c88e1b20bc4a744b18962224225fc4bf039d1c1e74e84868dff11a4538820d032a12643cb811d14d5056e182815a8de3280447983ac882f105c1e64235846a29aa36dc5f50db51b3618287708a9b37ec2a646cb8a761b32343c57f039112fe36584be819b0334365812c85d3234434382e88d63160435846759cda080c33a86910d4f14ec35346ef9bde1532374c53d03b10b6616c86e38b0219fc16d8e788db71cb42438e6d0d211b5674a86cf9cda19d22a6c5731c0612ec2a6857d043214ec3c886cd83923a542bf46c78ab61af631886b9897608642be87910d6314ec74a86a783b215fe243853c8407080c2bf468184063a1233fc7930afd19d63c98e848ce7382470f45739c0e15ca2a6ce071c3d002e005854c8a773b2429d45419d92150229ecec90a79196e32d8a748cdb1f3c53645198ac614621f4cb1507d10036006897e8c9f21d4339432995e61b3a191c32914e5078e0f18a6c81670c8c536405b8d4e29ca02cc05b00b101de0598076896312c410bc1cf042d11a62348a53080a083c327821f093a0202327c46914a6101441588f300420664435805d13e900ce539803300f6193a03eca7312020dac07c82d500f914de1b284230a6d19ae4d886c68cd3021c2ed810c8cc326ec4594235848a08d2234ca6b08d229c200fc01f0be904b609689608cbf) (ReplayFast.packedGroup 6 0x18b436e81b7052a0b4c30d89b306620cfc0b78e69028a26cc73c8d991b421c842f38c1317fe260c31e8163136e320c36187591bce0f84673892b075e192c3288203195612ec0b2857d105e37bc23382190f223a541118e911cfe39b416f81ad19f633f420c87950da603020a2c14513661e0c3b382e10f4a13aa0a2c0ff0c320214499850901ee05120dbc1b30376116a093c0010eb2200c093892a827b0f0c07040c3840e29b4230820d0dea13041178297017e02f40fc82290e7a199c1b98591047a0a9c2ca825301d611cc41d8a810cda1894204841d0536042409e83d5125d01de538802b093603a44ea80c3005629d403b811d13c229b446e844881871dec46880d714da047423086f50aca1bf4476862280ef29bc01580c300ed05be2a9816305c9030e53a89e113c6030c22441458a4e14e428886d10db2028c2468a8281870bb453a861d02c501de6fd8a6f0056278c538849b14a203a417680c31bce29d402d8e670bce304c7128e9d1a2236645ff81ff14da32540db868f08c2083437a80cd086a02fc05e80fb199e12d42fa854b0e3e02bc0e98da1075e173431686dd0c6208640b781f914da0834218814500ed05be0b782f19c0637bc2458c8306810b9622080fe80ef0b4c083837d0c4a03ac03b423382c611220dfc075060626ec26b40e194e607f429688b10e7e170a06cc0e101b20d220ddca73116214b42b28b070a360ca42d0415b8a4e056a073ca750b7e04343a080e683572bd429f8932834f148c0df8164831b379c1d74183867207e40c64167815e06fc64184b08273121c16f86d48193194c4b1896d0cc500ae53781390de606ac015818314e20c1c23a8a7506ce059c24a81bb14e628040644183937e1d7430981a705e2275c31a402b827200ac0d583eb030606ac537813900560c1c53a82328307137c2b08437137e1d74011863b054a060c12e877b09f61f920b3c3eb0de617141ac877b0c82275c0b3872b05ca1bb414a832313360c3453942338ef6185c0d9829514e106ae537813914da06ac015875d003626c432e41ab94e206ac24a8a6f027211d41bb8233066601ac033837708ea125402d899f0c0e06ec3cc433394ea06ec2f48a72846700ac09c8a6f0ef607a431389b083571264199806714de00ac09c8a6d046629c40d58a7506ce11d437981bb14e614b4458881314021672199ca6f005604e4536823314e212641994233944608ca199ca6f027200ac23a833303560d2c53a41ab8ef6241418b88e70c92191c0cc841f054a1834106854503550cce3bd86f314e606cc29688b10fe615dc30f42338ef61bcc00d85610eba02d44d888f30ad501ce03987c8827329ac09c802b14de08cc16ec2ed0ef61c8435287550c65095653a840d05b908ce09c802b14e20bfc3bd849901af234427d87c50c2e01b406b41b394e622c40304139893229bc5368a7104aa04e437b862b0dfa1594037829703660b4c1db8a3305e904e65368233052e04e212aca7114da12640158a6f04aa1bdc31586fd0aca031c3bd828685eb23cc2f141b394e614b445888130652168a09cc77b00ce083424c85cb11e6214409c8a6b017e02f40f681b306e60abc2c78a330bc50abe37e8a730a5a22c44098a010b390a5e24c829514e614b4458881314d61bd437e8329053d031e3f6825d07c2031a143c75d136220e2131ca750dfa1dec4cf89b109a20f843e485270c4d09565368a7100561dec1068499016a172c42881390aca07b437e865303a108be1068a730a5a22c44098a01045e29ac1f086b50de908ce53a81a08413139413141d78c0a149c287405b94e614b402d41b794da2ffc0ff8c95097e333c66c41a3999e0d42025c11d009506863bd83b0805700ac53786f0818729d43a288e7133e17bc4588a75141e1d144cf85fd018614a432f419794ea1d1450788b10a5a267c46f839909a206dc1e4860512fa139427081a30bed05de0958403008a1a5a0a0c125011900963a28a0f116214b44cf802501860ed43048605047e22a442487c309c208ca012c4e5004a16a2062c49515020efc0a0402b818a29c4015828114e60b4c24a8a6f015605dc538802b018a040c539417794ea0e2c1538a6b027f1254095820702ed040e53780ab14d61254095820701d2267c47384910e420a0416982ed07160a9c0b08177032e03bc4d984d103420e0c1c082970b66200c46981e50a36040c0eb813f0379075e51185270a7209e4039c07308950686095849105020b4c24a80eb077e10545408141867207e40a0419786ee1b1407583be82ef04ac248828105a612541db836d07f211b454081f907fd058624a812b040e1244169862b017a02fc1e880eb042504fe27284ef06ae110a081c6bb0e3103161c5802b050229cc1698495054e00ac24a8a7114da02e453982d314de0314248810314ea267c0f4820f00ea1752081c62b0dee02f405f83d10d9203ac4058a6a81d7117422c40c594da03ac53540b98aca158431540b58ef62202015ca73016a29d42318a6f09320d640158a6d14e20a5451188f3098a26cc322863d0c8629ac15282ed136a058c4548737000210443ac86c305ea09243dc87a50f6a1dbc4958375018a1934328864b1006136428d810d0a4e0a7a015c02b11e6130c4d8402b805629cc05a8a6f05da0e2c5388a2314d6126442880bd05a6)) (q (ReplayFast.packedGroup 6 0x23443ae866b1362069417a86ab04ba1faa07bc8d10ef60c5c51184cb1362092c07f86270b36183c35640e79052154a070c63d0881027e1b48104804b00940158a7514a2209432a856d0ad2161a012ca7500560094251858c804b29d4039806f14e229b4106816108c207bc2b286fd013e34446cc8bff03fe29d453880e11826179c53680cd096a002c15e8c95086a155425681d30b9a00ac0128a23074a01bc73c89ff1cce29ac0cb8de7061e37ec09f802f0c71027e063877b050d01ce176872102de20a40c682a480b70bb43908102804b29c4070809f004a29d453582ed11ce0544073402594ea027c5358a7105da007401289ff02ea04ac4cf88e70e42016c0c3819c80b700ac53a89ff013e29ac0ba812b11ce29c4070812505da054400e85fb0a36079407b807500b6162c4168b0700e6167c3ac419d817e08b44018001031e09fa0bac175013d063e1e280fe8207040c3c188a9031b058c220417594ea0bb40a2c8e7062e08ca04fca7514e227fc536820d02c211840f785650dfa056c473818d14ea009453880e114da34445ff81ff1826179c06684b50aaa12b40e988e702ea051404f8ce6831b23443bd83b30c45061e089872901ea1afa0baca6d041a058423086f70a6629ac211814b02860fdc15c87b682c30474535402580560094251890114ea27fc1354025804a24040a2415194ea27fc4cf87210d8218ca0a2ca7513fe181c28280d500ce267c12a412d825a2504688851f09c6320434781a2827f29b41068e251a221a3c07d8ccf015e17d41d786c681831cb450682de804b030453880e114d604fc53a8a7105da03041f783df12020094390816f10520a940b18988827f1dec46880d714da1bdc05c86fd018e188a092c98504d503de07080f70a720bba012c02b14ea03841768a6b0bce304c71289ff1cce34446cc8bff03fe29b464a862b041a033434780b9146210d407d84b5004a333c73c85550bea379c38f854b015e0e945118dfb03a636841d785cd0c5a1b7410186310d7200bc31c40c18ef629d417680c10e42040a073c77b01ad016e17680a314d6016c53a899f13fe180c03a81cb05a20b5422d87bf01ce146c0ad410382de1d4431e82a481ef29d44cf814c8183240453a8a7105da29ac4ff8a6d041a1bd430186fd0aca030405180f71a222ffc0ff8a6d192a12fc25a8a7101c2179c6098555095a074c4808ce7013d03de46880c70c4503860748a6a813f29b45ff81ff192a12fc1068a75133e00ac4ff8d11182610d42f382ed0aaa29ac677868f023a1bd430180fb0a3e1bf42b280c1014601c607082ed14ea27fc06080a315e636645ff81ff14da325425f84b500160af42e68da10c5a1b7403880251bce111410185f514d63a742f087c901ee1e8c6fd8103013e041c0f1862509fa2222081ca7513fe09aa07bca75133e16ba070c15b01cd030653a899f0b9e22bc10d810d115218142dc40a394ea267c3ce85ee813f29d44cf89ff1b3200fc2688631090a063201fce6714ea39e41d2803e80b729d44ff8a73038614b445885d11042181445482c90f8500ae02d8a530055023653981b30a5a22c4068407783d228a202dca6b0056016c53889dd13c2278c4ea8a6f00ee027c08e88dd14da028c14a89b30119028e08e8a6d0e4229cc0fe873905da18ca04fca6f0056126c4ea89e114e2016c03b89dd013e0a5405182d308c21bd405f80bd0dfa02b412b8590814729b439089b30c260214495409f80b6019c537802b093629c44f18a7303fa1ce404f82af0de9027e536872105da18ca046c61303561a12042c2ed0eb218ca03bc06b00ce29d4303899f10fa095202dca6b00ee29c40158a6f00b6126c4ea89e3013e028c1a1808c80b7016c538802b093603a403b898501ae0212051c2d3093604fc1408a51054d027e201812b14e607f439f88b10a5a06ec1f080e1033a03d404f408d94da1bdc05c86fd018e1dec143405b94ea01dc538802b14de016c528810302c229b2042c02b14de01dc53889e1093629b437b80b904c501de535802b14e2275424d80e9030e01dc5378a710056126c1768a4913ba278c4ea80c1023a2afc094812514da023439080c3052a021405e880306e6199c000823d02ea03fa042ca6f0056278c538849b05da030408e8a6d0e4201dc4ea8a4901860a540b789b308c6049455f808d11ba0d644ee89e10c0601d40e5814501fe186411b80851266142407a81150a4e177c29c80f702a2030408e8a710056126c03b8a6f13aa278c52480c3052a29b439082ed13c22774301814501fe072c4d986191266237428480f7010a14e4293835913fa234c12c82c701461be4288415187c6011c0a884e7053e1be4341857a830f1dec46880d714da047423086f50aca1bf44768622808f063c0c38046828b047453689b311ba1e0c3b382e10f4a13aa061c11d14da23741ac8a73036604f429688b109ca13bc2b284db053e180c37c81cb0f5a0afa060c07714de29c4015849b14a20bb44ee89e113c6275406187210182159405f80bd06e604f414a82d31366049c07f8113066a200c3338a06818329c4015849b14a203a453789e113ba01dc0618721040e0bb42f38c131c4a29241ac8e9d13c627546888d9917fe07fc301851b08c2079c0f2821119261b5c1458ccf03f210d425a854b0e3e059c0e98da10b9a) (q (ReplayFast.packedGroup 6 0x24aa063cc93086a059c6d083af0c5a080c0ad80cd09ca116c35d84ef0bc21c2445681bf05ae18e44fb80c7094d03365118e791bf60d8c08683a1005e230a029c49d050202fc401822d098e000411e825309060fda002c38b14e6010453a8a7114d600740c98a6d026e10ac24e8281096e29bc49380a1000a02fc029813506c20c7a020c04114de032e528858c808329bc0208a6d00e5031e0c28862808329bc1928a6b008223841d28de717fe07fc66785131b32344415e80a7093a0a0453984b70bce304c066871f03a617341878cd914de05844cf89ff003a288c0398639192a10d4538849d05022b1c0c980c7014202fc0298135063e052417140c7805e39e424e8e670c2237ec09f404194de12741408a7305da29ac479842b02c2267c00e80410e4229c40838191033a0c7c02b8001031e0132020ca6f13fe007453588f314e605840208a7080f3041c02b831e80ef2b1c350866480af064c0c88ac714061992020c2810e6612742158ac70dce08740c881930d4204cc0bc8819045a09440268213054e092402b846f114a0cac1e0402b992a29b42f38674803b00ac00e804114a60202020c01d0b0a010203aca7306ba14b450088b107d61bcc3ae81f1102623ec12f83b909b6107c03a8567112e1e9c42a82ca80eb0d741ce847e8083010453780ab00390106535804114da29bc00e80750efe01dc5388a6d041a048421289f480ef006c4d8890880eb29b403c8a6f003a010453a849d0b76006c3ae89b10cb9010600e8a6f005601045298813079d0106020828106aa031c53940418056007453780410eda14b4500856114a605541354041803a29bc0558a7300f229bc00e8a71005629d40658a6b000b29b452988f304d627ec51189df061200842b0820d0e02006c176842b025e12a40cc852f041e21ac0898551093a01d4381807702be04641af80410009032e5368079050229d43998a6a818f127405d831480fb0c840e34079805600741928a6e80c712a41f4401d803a29ba026c2d104fd00c610c81fb10021ac425182d8803b00740188563003900c652882fa804b08640fd8031074a032a00ec01d11e5007e262863d0c861a5200ec01d093a00ac251804d0e42131431e8694803b29ac00e877b009a29c407482dd01ad00765358a7101d20134012801d00560bb4390806300f2009400e8927005629c400f80e9009a04ac4d980630e4217ec0f288d30ef613ec03e84eb130e1fb406f40c39926069c4178def08ce380c10c87911d2a15040ec853d08f23a4473f8e6d0e5a0d8c31784ea80f3249c5118281025626cc20180bf017a131c1fb812701fe058c089861907a61084401822d15a2094a00fc2810c561c9c2f9401d97fe29c407485e7182600ac02680c31906085c0f081cf0e42036c4d98e791d3a00747348e25004a34446cc81ff03e2379c6738689033e33bc6fd81d3087217346d083af061e080c25d801f018600ac0f88de71a222ffc0ff804d14e203a464181cf033e366434481d30b9a0c3c0f08ce70bce304c10b8cef08720ebc6d08e9d003a389408e86f508c2333c37e8565056e056c06386590ec1007e649801f1d163a341ec894b0b62059406e401f84063a742f38bff0d7201e4318801f063103764178def08d1036e4d98a230c26021449540c7944639e41ac8e691b32116c18d80331bde122c2918cfb19fa1e5436980dd01b622dc08c8753095e03941af40c3804a00ac0268a7101d2018c00e8e251a22257c1b488031bf6180c1068ccf1b322ffc0ff86d7096a002c14584ad0a9e074c2e685e71826324c21a81671b4218b436e82db1d3a339c0f88de7075e320c03dce69040612ec60982b70bce36645ff81a7105e37bc2338e03043219fc01b853b1c1e38443ea81d9035e221444585c90a7a000c0d6813880f336646d0862d1d3a179c5ff849f0916320c0d340638e420bb4539852d11622804409826b0e4617e44f584db1492018c429885b0c66018409e83e1018613bc2b281e50ba501764dd84fb11a218fa026ca6b00ba1274026877b0056128c536801d004a0474538820d03de1bf403c8a6d041a041c536811d0946288c4ed89f509fa0be419e8169087a050c1cb407994460c2405a875d1362172c0d2882910560a3435580790ad50136535805d005629b400e8025023a29c410681ef0dfa127425180c714da07cc10680fb023a124c24484a3020e10c4350804d0c4a05f40a1814b0612204c539809f00f60f1c085824f048a0c141c7826908ca0b0c4f240c7861220a451182ed0ef6069417a88d10eba26c42e586ab0fd60a342af80c680bb29ac536805d14e2083400e802500561bd430186fd0aca02fc05e815b11a229b408e820d144627d44d881f109fa098453982f5020e0dac19e81690286052c1d1829880bb29ac5368a71041a34446cc8bff03fe325425f84b500160af400e8e69004a00ac34780e90c06304c21a8ccf017e02f42f3812d0e3e14546d081d31d3a18b42e6837101ce01745398a2310dd039e73c81f11bce0ebc0738def105e320c1a040e79c4a080c25d8467006608647458e8d0f22253436d8dfb1c050076039802b13fe0074251826a803b29b40b08a71041a07bc37e84610aca0bb40ad80f714da0584538820d03de1bf4230856502b60bb405e80bf133e00740128a2301ce29ac28a805d0ef6) (ReplayFast.packedGroup 6 0xb6c19e817b022e00dc2a38005077900ce73c82050bc6069433480330212045474589c902e5011e0018a6f0b1a292401fc8e7062e1dec1ac82ed11a2132c31180f701fe1dac0eb402b94d6379c00184ab1b5a34446cc8bff03fe00745388ccf0a260af42ab830f014e29bc17584ad03a610cc0c881930b122b1c4688de714e634443bd838b1c4a00ac53a8e690806339c677803f1cf203cc4fa88f314461d744d8824b0b5a29b427e85e3040a0694334889102120c4408a831302d605ec2c98def07ca11dc09d803307ea00bc31c403f8ef60d6409588d10e66109453689bb068a1f8c16e800909e61fb43b583e10a4e14e428085d30e120b1a015c77b06b20bb4468858d062e27fc4738a49130e25d410084ed01fe18143fa802b0fda1dac206850680572344311400594d629b43478c950bce304c6418d1117fe333c1a04003800629bc00e8a71032a280440986391445000e01584a3000a29bc00182ed0e621dec3de840b1052007e3aa88830cc1002e479801e800700ac00e81dd1bce2ffc0ff8a6d192a12fc25a800b1b32344415e801d14e2333c38f81d30b9a0c3c66c80030056075426981930322015456484a3039a001474e8a7314de122424983550cce29ac641868f08fa02bc6d083af071616342028e25105a226c1988dfb058a122c67389310a4600c60dc81c10cd9000e535801d14e2333c6f38bff03fe29b464a84bf096a002c6cc8d11057a179c60984350aaa12b40e985cd061e00ac56484a3000a3a745398a6f0d1e02bc6d083af07163894673858d14ea39a40238e7919060d044178def0a9a3a2c746857f07b2252c00181ac805700ac01880ab14dd00c6018801d032a29c2018c02b000a29bc5368a71064a29d45298a73003a011c00d88f300c6130c4d8402b803a00ac0ca8a70805700745388a730322064c015838b0cce12da015ca6b003a29c40c88193000a0e2c3338e2514de00ac39887210bce304c6888d9917fe07fc6678513057a029c01f8e9d1bce29cc1758183095a074c2e6830f00a6379c6888d9917fe07fc00e8a71199e144c15e80a705d612b40e985cd061e06440c980050716199c7128a6f0056179c609803f1d3a29cc16d83691bf6200c0188c93086a015c53782ed0289015e0b38da1075e320c03d8ce680a739e406d805b1cd2320c0f081671b420ebc10184bb1bf6014c53782ed0e42200c000810f01fd014e18a834f06a6014c7458e8d067e0f6c0f9818b0bea0c7c318811d0432324c38b83410e19014e74e86b90c620d8c3bd87f309d500c60c987bf086201e2015ca6b003a29c4539803f008e288c17a8dfb000a29c4537838b1c4a00c47348de71a2236645ff81ff14da325425f84b500160af400e8ccf0e3e074c2e6830f14e606440c98667096e10d42f3868f182604b41d782030976368401f80471cf2336408e8ac70a2e3a742fa813f0c623a2c746821907b2252c38b80031c0637bc24585230056339a018ca6d0d1e04746888d9917fe07fc64a84bf096a002c15e803f000a379c5398a6f003a0e940658e2514e22b1c0c881930a2e333c333871f096e074c60984350b9a179c096830f1b420ebc10180471cf2288c6fd82f51d3a36642fa863100620bc4396404786d201da01fca6b000a00fc5378a7505da051201fc01d007e0a0c13e866514e100fe53a800514de00742c68d111b322ffc0ff8a6d192a12fc25a800b057a1a3c08e804713fe239c4cf8e9d1bce29cc25b8c13086a179c4a084ad03a617341878a71158e04b428b83af0406014c2b2869d0d6637ec2fa8631007e01dc05982d1029d014e0238e251cce379c6888d9917fe07fc5368c95097e12d400582bd0d1e29cc25b8435128212b40e985cd061e179c6098a71025a0ebc1018da1023a00745638517032229bc176800514ea163452488e71d3a339c02980a31bf6015c37c869d190609ec05f8165045a20bc45e81df1cf20acc059405794de29d44ff88e7133e1acc03840539cce12ec6678a6f0bce304c53a899f1b322ffc35d8c8302ca20bc6f78467043206f4035806d0bea1e542478214808f29bc0658a74800b001400e819514e1010620183650d8900165358bff03fe0074539804114ea0e2c0028a71199e144c6cc8a6f093a0a0425b80ab1a220af43908731032237ec053819305da179c6098e251cd2379c09589270806060c1758e7901b612b451189b303a6173418780530bf60c7c469834f06a61bf40f98009067e02840238a73008229d4537849d05020bb400e800514e206440c987310e4204ac20189271446014c055831f08561b241b7805702121d82023cc93086a059c6d083af040612ec2be8c83008e137c152404788a618e435788c3130a0fd44fb80c70c3208dc44983d301ea1a3467382b701861c2406684e709ca1a8c0ab810d09fa0454023850a819b2bd414f850b01da15d2063ca6f05da1cc43908c831366288c06d8e79015634446fd85e71bce2ffc07f827919ce16f415b80c2814312741c5828114e612dc002804114ea29bc176801d14e206440c987310e4204ac20189271446014c2fd88d3001202ac18f86fd1bce2ffc0ff8ccf0a26366468882bd014e0bac25681d30b9a0c3c06d83590bce304c71280c7124e26cc5118a6f0e62100c09580ab003a064c24e828108561b24050836f017e0c7c02b81090eba)))) (q (q (ReplayFast.packedGroup 6 0x2344138403794e626cc277839908850006535802514e623cc5118813118622c45398a01102623cc17682ff032a26cc29680030a8600dc53a840f00020f7406d861312260e5432184f5112603d429f806d0835000653989b30a5a0f8412185a70b5213bc22d86fd09ba023c0e5806b0dea07b405e86450f7e142c000838c806f29cc50088f305da26cc296890f01c200dc33b80ff09ba25f201ac75d09f6234439785d903961c7438482fd089900965118a731402204c01285650abe15740ca852d14d601ac301820d009e019c0358a23136614b43ae84fb11a217b429a81b508861e3402e8411012a20c432280348087234403b402594e629ac17f81950a5a000c17688131402288c027807b04da0094021823100d6180c22d820d00ce090c15d84b2804b29cc1768a7501c20092033ca2311e626cc30980670c260bb44d9875912360212033c937019e0354069841b00ea1422012ca23102600244d9875d11a20f5c2c1802510e2099c44e82e910ea21e42a2871b0312019c38488650d1501ee511800911e626cc265870b13221d7427d88d10f1a18643f0853510e21bc431986ad0132114443c8a4101e21fea03cca0111e629441d6407180e203fa03bc4fb136601ac301820d073d01d6322851a80e30f5c4b9406d8dfa1bd2035c1cb0e1e180a033ca71032a08344ae403b941600ea027ca7310ee036411240159bf6013a003c1b10682368c00340118022005423540659d2e1c1a031ce950e0d015e6d1862c80ab3a7429d40538cae15ca027c5590ae5013632b855a8077291401d401d892e0072025c4990415011e2448182808706444af400991aa002200bc011002d00ee453899d099d00de5398a0f0be100761bb801c806b146c34c403382561b82017c27304ee27b2007c4b913d900361368013066e027c0078129017e00d40068315053a04c2009c0bd002500ae11c804c804f20b4412822a804b18f40b183d707f9007613789d0800729c400e8195000629bc012802b07d6009c1528042805700945378a71000629b40198a230ef615445298a6b05ea14bc091820d0a1a12a2001ca71004a000c537801d005e00ac0ca8074805700bc0128455005629ac012802f14de0fac01b84df054a010a01bc3eb00fa29d4201836514ea288c4df8a5311e6190429782370c3200ea017ca6f004a1bcc01b802f14e2065400e40378ac20232017ca6b0ef600945378a6d000629c40198a23005e0e9c529820d006e006c53a840314da04844d888f3055a08141f383ed0cc603e4084813b04ba1c140b8403794da048414284fd13e900ce5298080805f26c45368003004a00cc537802f00361dfc3ae86f3051e198c467825d0a4e099452982ad095202942974033804a29bc536802f0036000c012875d14de1bcc47989b1051e06a42b2877b0192294c0318996805f00cc53a8a6d005e16ec5354033804a0c94537402f804a29bc0f488d1061500ae53881950039009e3008378804b009400e819514e100966888003095636b4537801d1b322ffc0ff8025039a07140ea84a3093a3a742c68a751cd2333c0538513057a155c511800b13f2104c05a8a6d192a06047128de714d6320c4d1868f08fa1c7c66c830f0b2e02bc0e9831309d237bc23382191bf60b1470182db004e0b9a012c025102629bc500863914450096535802500060d0a012cde7000612ac6d68d111b322ffc0ff801d14e2333c28982bd0aae0c3c0538a6d192a12fc38f81d30866080c66c8a6f158e00ac05d8025009e00745378003005629c46678a6d17fe07fc64a84bf19b2379c68880a70e3e074c21984ab1b5a366428982bd0aae0c3c10180251d3a2b1c05d869d0096339c67789f91c4a011c16d8033005e019c292811711220c4c6f78467043200dc6fd8e02805f000c017801d14de000c01580bb14e22b1c536869d1bce34445ff81ff199e029c64a84bf0e3e074c21984ab1b5a366428982bd0aae0c3c1018cd9004a339c023803305b627e47128cef00963a74032806d0f2a045c44883131bde119c10c80371bf6380a027ca6f000629b434e88f31446069402782f513f2389474e8de717fe07fc66780a7192a12fc38f81d30866336434784ab1b5a366428982bd0aae0c3c017811500a637bc18980af190611f2029c2030a61013e4d88a2311e60d6418b89ff0b1a210c0198639149202a4415865b0d5622fa019c9b1144623cc4ff80330c7220b4027893f015a1ab2027c99f0ef609740a683030c45011e0018a6f14ea1634524803e8067149c3bd83590b1a267c1108147149224443b58158805f26c43bd8626804b1dec05d8a6d023a0c7c56381930322379c5398d110b1206a40198e790eba26c4311808713f2288c3f6879519ce389417a8cef01360d8c4488dfb005e18c4189815d004900ce536811d009e14cc211881902960f32015ca6b00060d0c0018de71a222ffc0ff801d00563a740238a71199e029c17584ad03a610cc2558dad1b32144c15e8557061e2b1c7348a75071638943bd88d10bce304c5368c950d1e047421a812d062637bc4fa88f314461d744d884fd0066000c015801d1a223a740238a71199e29d46d68de7095636645ff81ff0a260af42ab830f0716389460980a705d612b40e98433192a10d453685e70d1e04b418989f509fa37bc23382190ef62344125811d158e) (ReplayFast.packedGroup 6 0x2e5378041001600545388a73102e29ac0008497032a02e409b8003007a09d40088a72802b29bc020800b14e229ac0008497032a02e409b8003007a09d453983cb09720e041c185d713da200c2e38016801729cc4098003000209d40208a6f002a29c45358a73000204dc24b803900160c7200aca7514d6237c5398a6f141e26c453880010082000c20384970a561d744688a6f14e614b40ca80b9008600540fa805514e5010e37e86f308e100461e584b907020e0c4f68803002101065398041102629bc5008a230c7101065358003008229d4026800104de29cc0bb8249003a29b44d98a6f102623cc2a188b5115629b45378a731402288c409804f0a5a0bb40008053130a1d9c21d84df0085014e5378a7314020eb2020ca6b000201345368053094229bc4b5898511be000c000826f136629cc50780570d260104487405794e610b4507852d05da204c07080ff0e4a137402ac23f09b500462e3801080a729cc3a340438896010a026ca6d00021c2c4c28a7314de280447983ac808f000400184b9093a145201fc81311e627aa01cc001093a04840018275017e02f433884c7008a08ec332810101f900c60008031000500de05f80bd0cca0222018c247098e18da017c003000209d41fd8416805312540ca82cf01d60312010c4cb0b0603fa003c141089d000653780070002008432386490f4229642b78654804300040038a590f1e172a003c007000223cc5118a530c2a0084529877b0b6900465398017165229cc53a8a0f11be04bc29686f3099a03442e7828900220f842f283870b360e6c281871a802f29d446f812f14e614b437984cd01a2173c14483bb0bca0e1c43c871a800f0004001820f0932001c5368017066e0b4c240861b094a1dfc46989b10eba1f7c31184fd003629b4538820d020e29ac2178028802f00041bf8a72802b020c3f08091012500465398a0f0709002e1bf8a72800f000c24c8001041e001c240877f0c82294c2e5400780020dfc539400594ea267c46f88a30f0a000c4e087a90f661fcc04e816c80030e2c00280bb002223cc000800314e201ec535811f002e128c18482d70b561dec05a87b103a100166888bff03fe304c2f386d70d12074c0cf801111e6000400183371c4a29c403d820d19ce29ac641868f023a07840cd8ccf09ee00dc0238015058209b401c8dfb005e128c2498aaf00160c2464a800501f6204c3e0805705ee379c1a7804d088a18c410c81fb00ce39a402e872d1c06245c00382b3006100be0008003002a00dc535807b14e20474106800d000609b451188f3066e178c0128721010d009651188f313621d74468877b040a01c42f1829105ae0cb200ac0371a222ffc0ff8c130bce1b5c0cf868903a6320c0f0807b14d61a3c0cd84f7199e00447128ce7000636b41a189f5005e26c43ae84ab0ef619bc64a800509e2023473485ad107224946f382350f62166400a89170a8e030415a84bb08ce009201bca75006e128c0d040378022399c71281971bce34445ff81ff1826179c36b868903a6320c0f0807b14d61a3c0cd8a7500b6001402b800314e200bc1608445033e13dc6fd805309760e94037820d01f617d431882190cfe015464a88f3133e13446678ce7006e0764396853d1c06018c48b8791000e39e43ca8431054205fc104402f93621524524803e802329ac24c800105a629c40ca809b08c623cc51182950006091c19b807500f6083408e8347059e11c430184c10dfa159405e80fd005e025c2c880111136056c236847311a6027c04282a7055619b204fc9b10bc6135204dc07b14e229d40b08499063a02f40018001066e0b4c03a8a6b013e09b438a87fd054e02840018001068e29c40ca807b041a10c4083837d00b6026a050c07b14ea0584538820d00b601c204fc07b14e206540b08499063a159410681ed0dfa056c53a899f13ea13c40de409b81d61baa04cc1db06b500a6538820d023a13240018347032a041c014832f067a05ac166859307460902038c7dd05660ac450d40178176005c4ec406581c201c202ec0650d9e39e437182db00b902562f1809a811f0e24536403591be03bc2758451136600d41f086210ff2272a03dc38b14da01ec24c84a3001501ee000800314d629b4538807b01020034479872101b6021a046ca2311e621ba043ca2309be0932042c00100060cdc1368013081e091c0ca82d308c6201422382ed00b61c841138391136e03d431e8236810329b41a1407d8bbe0bca03dca6d14ea01ca03bc2ed13210196400858100aa072429e80630f9a019203ac277101901b647981f0800329cc47981f114e6204c50088f31446236c0008a6d14d604742968a71041a0aa423885650dfa1f242f082ae806f29d473383a5006d019e4cf80b4804b0864012405d80aa018c3884001800223cc0f88a72804b1b3c371805503b2009429e404393661d7427d88d10bda0f5c1a483f30fd621e43ff834c806f19fc367805500c61ba2000c00114e10096031806505b639e433d4001893200940ca89b314d600042ae855f0aca0d6c0358603041a00dc309889301a613ec25e403794e6204c0018a7314d600040ca85650aba157c0218603004a01ac106826d00ba0c9c469803714461a2a02ec55d0abe0d6c4d98a730a5a00dc11f805d09fe038c39a898e80bb29cc11f810d0a72)) (q (ReplayFast.packedGroup 5 0x9bc009800d008e29aa006ca6b0016003c5378a6d11e6000c0088a71001a1c8406d8086802300143898a71002e083400081370016000c19b800f04de004c537801100360054012401b801e000400183cb14d5005e537801114d90056000800300560dec099401180e629d2007ca7114d600440008003001e020429b80148023288c47980010006003c0408537034a042410282f5041a234400589b108021d7400883f5002e0dbc01b80270ef60a4200bc8d1000226c43ae813b04c20a3c08a811a80230004002800f0102000c29b8a2311e6081417a88d1000226c43ae826b130a290452485db0cd2193429c8011110e0a4a007c00514ea29bc47089ff1446002c00080030036003c2bc8016801f29d40078a6d0002000c13a802d080e29aa00dc01514e9005e01389ea802b001447082051276288c17a8a6f136200042c68985148229241d480118002000c005833704ea1d7453788d1107219a4293853904b6182c35487c8801f29bc0708076800b29c453580050002288c095800f041a00443c78003000200f44d8875d11a21f7c2128001000600f446889b10eba016404c882501290046007800102560654002836d002a002c001807f04ea0cdc1698033005e083c180889b01d610a416780490189003e000812b000a0db400184010016003c1378697084e0e2c2e08003134e0d3c00b400f94da1dec385400594d629c40108a6d000a004453785631425001600e800107e20e0c1c08377120200140088a7514de000c00784b900360f440f4899f087e12a408884d108f500865358003000a002c0258a710042000400e837714ea240407780110ac6232403e810d144601a2010c001003a00442b1819507060e040108003000a012c005402188b6200c035401d802200740058a71032a288c0018001000a29d45378a6b0796158c0108a6d00961e3c462807d011600d200ec0030002001400e8a6a800b001453840218df600ea002ca6b0022158c53789a914da010c002401785a6000c0008275080e04ac20a80288023002c001800100fe02fc05e83d1066e09d4169889b041e29ac203812b0066014400b8415054e004200bca7114d629d400580030002288c1698a6f13fe09d42658337113626c446f88d305da008c03280ff14da181415180430bc6177413040158002127400a807914dd0056535801514de23cc0f84015800204ac0018407001609d4009833714de1204169820f017e226c01883d114ea16dc02280510472200c08982ed00420a9c20a8011805229c2005ca6f001629cc5008a23007d002e5358a7114e6002c05d8001092e29bc1bf89ac801729bc005806d14e5) (q (ReplayFast.packedGroup 3 0x6453680030946127439889bb0985000e00c8a6d0156000c002800914e10016005800514d600645368a73001a29c2001ca710162001410f800b14d607dc003801914da06540f581cb001a29cc500800309de288c02f862880132804058800b14d607dc002801914da06542d2800d0bd607ac0e580091366184c1cc80b7098a023c43284f51482193c1918632801b02c40ca85eb0b4a271c52884c4801729c40058a730119002e0028a6b03ee02c400c8a6d06761c4c30d82d105aa1efc055831e800f115c0034005803229b41a1400380061474030400394e6227c0a940018002127400287130016003c00880010006) (ReplayFast.packedGroup 1 0x53780010006006453684a3093a0014321863d054a2c4c17687311152259c00f840a800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808800080a00000441000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808800080a00000441000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808800080a00000441000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 172, 178, 182, 205, 207, 215, 231, 235, 243] 0x808800080a00000441000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

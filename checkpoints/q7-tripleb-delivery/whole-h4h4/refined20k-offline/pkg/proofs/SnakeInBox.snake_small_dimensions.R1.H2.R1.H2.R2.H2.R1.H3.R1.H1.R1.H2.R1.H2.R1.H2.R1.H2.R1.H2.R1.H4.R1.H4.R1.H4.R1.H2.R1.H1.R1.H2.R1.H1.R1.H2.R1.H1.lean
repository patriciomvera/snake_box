import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3746684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642b819) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10e1d1)) (.fork (leaf 0x1021842e851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f2fc)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x112a23)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x620bc1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xbe15c2781f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbfd782ee)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b616c2581b) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1df)) (.fork (leaf 0xe21bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac728e3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3ac568ab)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xea1cc32835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13625c49883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e42c839) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x10817b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc5582b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2984b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee15c1b817)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c578a7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16228448889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb4d62234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e80c)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2444788b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0x103145) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2984b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668c5)) (.fork (leaf 0x10915d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ae15c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10317b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61dc39853) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbcd722e2)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a31461845)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c668cb)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842c821) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10813f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11a804)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121ed)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x123816)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xde1ac3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x122814)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac578ab)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc778df)) (.fork (leaf 0x1a626c49883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1021f43d83d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa33462845)) (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x20220438841) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12e25449883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x108a0f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642b855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043f879) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021842f859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d84b) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x1aa25449815) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea39471865)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbc5712e0)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3946a8c5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcb58f240)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21842c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043e879) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac2582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10413f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc3d802fe)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb355f2bc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x10d1a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc05792f0)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2344580d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcf597242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1b21642a849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14622c41803) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625c49883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c436851) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda19426845)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11d80a)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1111a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d439855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb5563234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xb215c2a819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e234466851)) (.fork (leaf 0x10aa13) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e88c)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61742d853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda19422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215429845) (leaf 0x120890)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x104a07) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394628a5)) (.fork (leaf 0xf61dc39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354628c3)) (.fork (leaf 0xb614c2581b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da3ac668cb)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc578a7)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d6334658c3)) (.fork (leaf 0xc21742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1a224446889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb4561234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x123896)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xb215c2a849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc157b2f4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19231c61847)) (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc738e3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc33837) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10815d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021c434831) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121bd)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43685d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x134838))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc29833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19631461883)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220430841) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43582d) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x17a2ec568ab)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc6d8623e)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x13625449883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021c437869) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e434839) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xba16c2681d) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d18f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb255d2b8)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1dc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b43282d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xea19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15429845) (leaf 0xca58d240)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166a149c2931ded0ace1498ef4855b0ab454842b18b3e2ba42cb42af8b5e166a156c3dd15ea0f7a155c7630ece2a7a153c197054d0aa674e84f91d3d0a9e29584f10a9615e214dcee10b863b8a149cef103323bca148c7a90f4e0612145c23b14290a265288a9e84931b7c124824e850f1bcc4e142858f9e2cfc3e342818eaa2cb43ab426d952607ec136426f95161bec3fb426d8b621672135c4e915f613aa134c81b0fe5099e3cf8a550f890996461818484b32a3c12a8af906d1095e43489bc84ab0db454742538f3e2a4a128c1990be5093e3cf8240849b166c549424786220c2c0c14245898e133c04584f5030d08c618d82308483295c3e2423f9462285a11ec41b082e061a11dc97312ea061211cc5d70b2d08de4a28949153d08ce47b8232846b24e44998a9e846723ec0c44231862a060a111c75f16521d62110c1190236061a10fc5d90b2d08762cb821b87660ec40c14219874e0e940c1421389161264451892c841f0dcc1bc8186841b3c4c79141af835e35c2104c1af1add07f60d78d6c83eb06bc6b541f3835e35a2080c101191107c60808c8683df040464241ed8202320a0f5c101190105260a48c7a83d3052463c41e7829231da0f2c14918e9078e0a48c728343068462e41e18342316a0efc1a118b107760d08c5683af068462a41d583722ffa0e9c1b917f907460dc8bfa839f06e45fc41cd828e2f720d9c1b31799072e0d98bca836b06d45df41bb836a2ef20d4cbaf037606a45d041c983762e720e1ca7f0d91018e5408062809729f402541c18156124408541bf875a060a0dec6d30eb906de547855505da0d920d8c2ef151d06be6b280011acd06ae3e987d50fae1f640c4889511322a7a0d3ca8f00aa0db401f810e805f042c0178110834b25dc4bc818483472a341a38035069d0686628818f18a505266378c710dbd040663e819318fd03fe07f8c288017002c61c8c290292002c0d681b9187204045f78bff1822002c61d8c19184505266018acf180904066148be5158e2f9a005c1bd020206e460081ad17e606dc5f181b317a605240d181a5034e06ac0d0800b1e423c7c5b1400b80162dc20d0c1a116fd06ae0d78b88834f06ac5cb41a5834e2e9a0d1c1a3176d05260d88bc4820306e40d68147036606d460a8c17180630145ff8bef17e22f945ef8bcd177e04040d481a5173e2e845cd8b8f02922e32080cbaf02022ea20decc19184d06ee0dd8b8b03162e320ddc1a5171d06e65fa819117ed06b60a381b717c1051e0dc81bb035a06a40d28bb117662eac5cf8ba117362e3c0a38b8c837706d45e041b983662f3a0dbc1b7036a06c45e141b783662f420dacbb900062eea0d9cbc7031a2f220d8c1a3035a2ed20d1c1a703462e920d3c1ab034e2e520d5c1af03562e1a0d7c1af03623c7c78e8b608363002c5b741af83422df20d6c1a303522e8a0d1c1a703462e4a0d3c1ab034e2e120d5c1ab035a3c7478d8b5e835b002c5b641ab83422dea0d4c1a3034a2e420d1c1a703462e0a0d3c1a703523c6c78c8b5c8353002c5b541a783422de20d2c1a3170206940d38f171e2a2d620d3c00b16cd06960d08b748347068c0d28f191e2e2d6a0d2c00b16d1068e5bb81a195022dca005ca7d16c900260048b150015067e0048b13001506660048b110015065e0048b0f001506560048b0d0015001e0048aef001500160028aaf000d064e0028aad000d06460028aab000d000e0028aa9000d00060008aa70005063e0008aa5000506360008aa30005062e0008aa1000506265418a7f1535061e5408a7d1531061653f8a83152d060e53e8a811529060653a800a82ff29cc005417d94de002a0bdc9f9001505e64ab800a82ef2554005417590c6001a0b9c85f000d05c6419800282df20a4005416d904e002a0b2c6b30005057e349800682b71a4400341558d1e001a0a8c667000d053e33180068297192c00141498c92000a0a3c6470005050e003863f000904fe003863d000904f6001863b000104ee0018639000104e60018637000104de0018635000104a600186330001049e00186310001049600486290015045e30b8008820f185400441058c260022081c60f001103ee306800881db17c400440eb8bde0022074c5ed0011039e2f3800881cb15dc00440e38aea002206fc57300110376252800881b3128c00440d7893e0022067c49d001103061838004817f0c1400240bd8606001205dc301000902e617f8004816f0bf400240b585f60012059c2f9000902c617a8004815f0abc004409d8556002204cc2a90011024e0c5800481230624002408b830a0012043c183000902160bf8004810305f4002407f82f2001203ec13d000101e609d800080ef04e40004075826e0002039c0c1000901c605f800480df02f4002406d81760012035c0b9000901a605b800480cf02d4002405781660012027c0b10009011e0578004808b0204000404380fe000201fc077000900ee03a8004806b01cc002403380de0012018c06d000900be0348004805b019c002402b80660002014c0310001009e0168000804b00ac0004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7be20d8d9a83db10646d441e783ce07b41f98d8a83db106c6cc41e78832369a0d7c1af03ce11ec6aa41e7883a358a0f2c20903ca11ec6a941e5883a35820eec1fd03ba11ec6a841dd883a357a0e7c1f5039e11ec6a741cf883a35720e5c1cb03de06d463381e683970fdc64941c9839207b40f281dd18c907261fb8c908377073c1ef83fd039606ec0e4841e8af3394c72885791ca211ac729457992762a4210eca930baa08722bbca930bb2087223bce2d1c5e0f3423b4575831a19e433b4573833e29c2041c18d0112020a2b8ca8b1036118a2b7c5d508b50f4e00083d28ad7063406280a5010515a62318a8a855f0abc549433193de27cc19884ec85bb063c16e4391831a0e4215dc001058a0aea2aec05b151d0a8621282a0876b2a4c1da821e8aaf103457d840e8a93013c038840a8a8f1044562840a8a8b24a4590892e8a872a4c2ce8b090b350af615e81128a7f1fcc54540c38322030a29dc59d152514e62cf8a92800f001c41645378e6e2a1a1ecc3d9152114d600088388a5f03d4542452d8fea2a2a293c7f11515148e4668a908a43000415d451b911a2a32253c88b151905060c7814087af0f5c54843db87b62a421eec3dd15210f861f08a90832b065425340ef81de2a1207cc0f9150903c60788a8481e703cc54240f781ee2a12286c18b006d0d161a28a8c861300141844197832e15e203dc00300f5142e0c786b486cf0d9c547434f869e2a321a6c34d15190d261a48a8c8a131ccc54345078e5a2a1a282c735150d140e4418a8c8a031cbc54344ff910a2a3227ec19f14e113ee4448a8c86df0dbc547436586ca2a3a27cca1b1525139650a8a9289bb1fdc54544d9943a2a4a26aca191525134e50b8a92898b166454944c18fe62a2a25fc7ef15150026004861a83bf13ec27f8a9c83a32a4c3d587b1142d01260248a8d0cae2a1a0dac1df036a311c61f8c3d02422a120dac1d1150a306460e81b51806032c60244b99a760e4c69c44b795161fc459987f489570c7c192818281a72a4c52a879f0795034606980d1030512a64938b451259129665f8769198106f63b081bc86d32a3c1b2836905c200fc0c344a393de12864df8b471371107e20f8bac85370a6c773449f85363b920e8c1d118650ff61fe8bd887bf0f7c5f4449d910e2a3224dc9c913a60a2224ccec10ace3b0a117c22b15b208ba249c5610a9e2a721bdcddb06f63772243cd0f0fb63442241ce2d11fa38ba23ec873064224a223dcd4b084a352223ccd1d1a1e3444576447792122a7a23aca8501e22b2c077447390361fba231c6a10fdd116e17684ec88b305ac2754447951a10ee1a7834b95660d2a21cca8f061a122c1e1423984722a4a21ac2cd09ea132a219ca8501f22acc07a443190da10be328888488571bdc37f8184884b207c54542b185622a4a1b5c6dd0ea9074e0ab8350839b0dac54741b98e1e1c440c241ad8a66131a0d0c565077d05260c5864c828f1c2c3818184820322bc455818481ff043c562811481fb376c1c58ddc81ab24ac5a48926801710942158101029206cc63681a103a607340058147035a06e46268c3d189e300c60c80fd180630f45ea80d5150903f65ee8bf101fe300c61e80fd17c903fe5ff8bed17fa304c61180ff186907360e68c0d183230820e9cc1903a6308c61b800b189d10ae1fb8c96884b32a464c41e187ee32520d9c1e1084a074461b81b303a63092212cc4b03a230c46148c49187e2b4461e41d18366306461041b5835230220d9c1a9039a303a0d4c1d1084a10ac0d981b5083e06a2215c3fd17b510961ef8bea883f2ea40308baa883b355c0038d588837364c0028d94883336844398da2882b397c24a8e5c880b3adc1a38eb885370a6c77185b31dc10a6e14d8a9287ff3c0c0cf8f0483ab3c2c0048f0c83a7073460981d507be06b45f741cd83a60ffc1fe81cc87ff0f7c5f643fd97aa2a1404b8bd687ef322c545871319190fce6c382f31b090fbe0478a8484ff343c13f8d1087bf2f940568be687ab1b7440b826687a70b9c18f82ba8627000418982c505750f4654883d1169623421e8c8c915210f3e0518186879b38b471782c9121e2a421e5ca93142a2d2c50d41bf875206fa1e4c04700ae08a21e3c07300da08a21e2c9bb166a27021e1ca8f041e061c02a82588783101c059840c877f0bb427143bd92ca259c0c243bb8e622a1a1dcca8f09220e8e02d836483472a341a781a3099e131c05f808b030d0e4e4048a86872307e4041438f89ea13dc0c3437d951e0dac55c836e86e3224c44e818886db2a444678b4311a10d86107834880bb01741b5435d91962a421adc25f030d0d664048a8508d202540784355921624440c4435184522af411643478a8e275c546433185da2a3a196c2e509ea0c662768add09cd0abe1cc82ae80c3018454743178efe1df454f4265918a099201cc03915090c1e3ce879b060b21940c2430391862194494429b9dc23b8c14d8a3315210c063ae8b190eb50bfe54588190f3e1fd217ec97112de061217dc369151d0be66628cda84c7343c1318d1085ef210446842f595161bbc3fc40998132027411242ef91a62a4216fc6d70f890a26523828885bb1af435a42db9d96065c76642c99c5a107471742bf8732166a15ecac3021d0ae66ff8e14856f39a40ca8e6a85673bb415942b58b62)) (q (ReplayFast.packedGroup 6 0x1906320879e8d77295436e87cc8d732a4422e82ac85ff2a2c3cf8a8b05fe206459787ee8d6f206c3af46b5837619940f584a505f10dde1ba837715391ace547825f04ba0f0c10782e306dd1ac604a809706b91abe49b89288d5b2a140798abd01ed1a7654584c109ba1a7414846ab86f6373c6d78db88d3f0a4c2dd82b30d51199e04a8a848017199464c869f0015199662f815718c1126624c8a8e837706ec54246638cc6199c5484579950a15e43328a8c8d533c040ea469f836a06ca218c6f3150d05ce5468651086205cc24e469b8aaa14a232dc69f0cb60d3234cc4a519351a5e176846d8aaa138a0a4c46508da2a720a3c185028e1a7c32d814885cb0b9420b85468d2b20ec42a8534824330fc0908c3c8d271a6c34f8184894f2a442538a8c8d23258c50f468f94ae178c20841038992131c08186528d1b2754143468b85d21482344c38f04d51a1e3b086d10ebd04d609a851a87030e040c346818a562a7233fc761031119f60b084f704d519ee68787dd1a2108362528cc8835330640d441bb841a01240dd46799b72373a019c52f006603c2216ce2d085a38ba33bc5e105da101c58584128ceb139c57c84ea8ce73a0c74842d795220b4c53e82d68ce32754543466f99ca33b2336c5b10b4119ae68787df1a210d5671683551c5d0c8e4ea89ba863b0c8c18e81828cd3027c06146679ae60b546ba46659ca211bc72946639ae60b4c6ba465389e6194a0a7c6dd13de0dac0a7875c8cc302b4203465d8fa61972253c8490a3605d41774135962e129a097cc3f187a04bc09a81868cbf142c0c2465d8fb22a7a32cce251c71195e4f7836a8ca713c454e464f93aa1bcc4f789bc8c9b33b46814649951a1954324464b93aa1272324c9d509f712745a084fa8c8f27544de415189fe054428d46458b6a1312072c0e51539190e0c2863d029119062ea85e309c918fe54985d9056114b625f8b2f0a59189e10081ff0c4d18f63828701030918b624480c908a90e4637c86f503090d363288148819b0eb4066839086930d24579834c81a30344316463b8dea0b7231cc95f12c2061231bc8430a6918d63e78b2b0f9518ce37d89cf138518c616385208c5f02541ec462d891211521c8c0a901120e42315ca93145a258c2694629807a0674286446f88de250c5484627864e0ca40c1462592d225ac0c2462390e2249a235c623127611ac5484623927e2a32169c2d3109a2a32310ca91126e0d7230fca8b0dde200426e461d95161c1435284be8c3709f411245cb89e6172c27646198bc205a427146179d023a4a0fece771caa07f230ace311c85184e0f98e228c0f382471145bd9c1238722dccde11bed16de0e78dca8b6736d46e5441d9b6a374220cc41d083116b668a8d288b57345469745a599d233fa2d1cce91a090fde1fb8cda83af075c65b459f993e32da2cec1d71961166e64f8cb088f70fcc2db8e3287e707cc2d98e1e83e707cc2d68e0a83e7079c2d58df883cf079c2d28de283cf073c23d8dcc839f0fcc0e781e703e635ea1f9c3f31b6d073e2cd81cf0b4635022cdc5990b3e34aa2ccc5970b3a345a2cbc56d0b3634022b6c56d0b3233aa2b6c3f70b2e33721fbc1eb07ee331a0f5c1d703d632ca0ebc1e303ae328201bc00f001a062c02d8247006d101624a894e849302b42128248833f202c0cf894113be28f453843ff94c21b2a151ca6b114101962b68064809b15b402641c98c0e0a8a0d4c1a9185a07242028c4483c706a40f183ff185d0a6e2dc829a85b70b6c2de46118b7216f2307ce991d51183674d8ea68c173a6475346099cfa3a322f9ce7d1d1517c672683de8bdf38a471f45ed9c5638f22f5ce291c7917a66ff8e168bcf380470b45e59bae37b22efcdd91bdd17360fa8dc08837106c6e141af9a6a06ba2e4cd37035d170e6868d2083e3342c69041e99a1a348a0f0cce319e9002e0058cd2835307840d48c0a83c3301c60f41d59df607520e5cefb1dfd06ce0d98cba801706cc0058cbc836b072c65141b38b8607840f881e9036a06cc63545c38396329a2dfc1cb1949075677e81d485273bbc149429b9dbe0a6a2decedd0535127e76d849e8b773b6424f42db9d6a0b6a2dcceb305b5107e758841e882b3abc20f43fd9d5a0ff21efce5b07bd082672c8208856f395c15b84151cc50ade15b8e6e8b6f386c2d9ce070b5b37d42d5cddf0b4b372423dc3f31b6507d66c081f48837360c0fa41ef9afe07ba0f6cd7d03d910666bc81e687e707cc20c841b1aee0fcc6c4441b8836365a20cc4191b4906be6a381ae83cb35140f241dd9a86077220ecd3f039d07ce2d181f3083a34f423d8d4c883b10746ad45a39a4e167e689859d99fa166e673859999b2165e66183f7995e07ae0eb8c9c83c7310c0e441d7880a0fdc0f581e318c631040eb43f787ee323a202cc2b07ff301c60d41bb973606ea106cb990375075610681d507fe3c220eac1d51e210836106840507fe3c1a202c1d51e1d0b6e16d8ec9080a3afa16dc2db1da5107e20f8ec7080a3af220fc2db1da10ff61fe8ec5080a3aea1fec2db1d9d0f7e1ef84151ccd0f7e15b8e728413082420a8e6484130adc73841fd83fa105473041fd856e39b20fac1f503fa0fcc6c841fd8836367a0fac4191b5907be0f781f507e6363a0fac41b1b3907be20c8daa83db07b40f783f31b19) (ReplayFast.packedGroup 6 0xb4a05dc02f034a2a2c35180d7150d00be01785890b222a3c0d181710b2216240178a8b031e0b5c1e086a50d4606142bf834b151e2a142c980bb10de14d20d1c2ed0a8d02ee1e8885b10a6217436f807500f21cfc52b86d30aaa205c392824f0f3e02ec34287cd030e000c0c487d50fba0d420b8c5910b1218040178a8b031e0b5c1e086a50d4606142bf834b151e2a142c982d907c20fc40d6817107a2216c42e86df00f21cfc52b86d3102e093c3cf88e9143e24bc5168937034506b62c885890afe2a2c017818f05ae0f0435286a3030a0d2c54282d907c20fc429a8865151a06b4516879f0817295c50f43f1951e0bb42a343e1831e0614547807507a221bc29a43d187a2155439743d185e6151a1a5c6a5031e1a8c0c28a8505aa0b64423814d02a1068e5468533061e083c1a581a286c3103457b840a85b32a441f08abf07b50b5e06b8a8685a72a2c40b861c836311ac4944175892a1aca0aec0550579025e04b8a8481d31c34545402f805e03a20aac79f14aa287a076c003084e061a074ca8b102e1e7c2968a8681af2a2c40b8726815f2a341878360805f1c4454888ad031e2a2c2bf85890b221a943518185005e08ec54780af00ea1e7c52a8a1f145a21bc0a8853510b606c439c40af8afe18043888a91115a2a2c35286a3005e08ec2c885930b121a9c0748a8f0bea17ec0578a2d0f3e287c52a40af831e061454288ad029a0d440a08515099a03040498187044201540aa80930182061c0768a850082083c356807b01ae02ba0aaca8d10ca24dc39e892e82a3210416980e5835a2a32057c0af01c903a64568a8b0f2628c450f8a54819f0154089402f8e8e2a2c38885f50bf615fc2c485930b2200bc28a80cf102e03a43c9861f150d03a654586a5031e1a8c0c28a850dbe01d440b816906a21e7c2118097152222b41a38533151a219449b884105ee1884488815113fe1d5a067c4eb095a0502017ca8b0d4a063c3518185150a1a9c54888ad005e211c51682d900ea057440b80cf15161e4c40b861f150d033e3cf82d70182061c1108753012e0fc2017ca8b0d422a14353802f012e033c3c988170c3e2a1a017ca8b0d4a063c35181850d422a143538a91115a053426684c7018203a41c784f105a6055427b822100f2138c3a98a3106a200bc17b874f07a1055607480c1150a0504369815d09b60884545879f102e1b7c00186a5031e1a8c0c28a850d4e2a4445681a510de14d40ba86ff06a21d4c4ff81548eaf1f743e6442395160fc639584dd0dde2a1a16cc697151d0b5e2b78a8e819f2a14009814d099a131c11380c101d20e3c27b84f10506088454e80cf01ae1ab4020802d05ae044c08782bd05b2072415083f107db059c271402f91fa108c1f883ed153a027401741558f8a1f3405681550fba09d40c48a9d10a6033c2034753950a0d74310874f88d62a343a5c0410d591d1e2aa8a8e85ef2a4449b82f68e8b02b405583d48e73124439c4741829a089a39fc15d0282022c273473d892a210443288ad047614d454788eb05e61ce637a8407015a0f5221dc0b9017a10ea396c85b0a691c46388857f0b261cb2399c6a70e0a1cca397c85b0e5d1cde0a684c68e6b219431b4733950a010423480f68e5f21742714623924e188c397473193de1a32397c86f05211a36434868c8e5b2a2c397879f150a1cb40ba472f95161cbc03b8a870e12205c3cf861f09ba2024113472f829a0502396c07515161cac4008a868e570a3c1134729815a044a06fc0d901be2a72393c79f0a591c9642d885d09d91c8602081868e3f219429a47018e022a2a38ac6a70e0a03e2389ca8f039a2ae41b74711812a2a12386c8170c391c1608d8a848e03205c30f46ff90022a1a027c10f009e042a1e0c6a504c900be37e802f0782061a0baca8b102e1c1c26e41518a3605440ba81888dfb046405081108def03c403480f28deb124405584068dd716fc0d98ccf199a1a642cf4087844e021c11546e98dbe1b7427346e7823a047c54e46e58182061a145ca9314aa0a2a10bc2f1151d085610b8215098d078e09081e28dc72a4404a86bf0b822c0c1ec45f18b6a0f6221bc46b092a10dc49742698d4209a224cc19303110a6e24c829a8af315e42f841fd9cea15e40fe43fd89320ff215bc579056d16fe33285be8833198c20c41cf8cca198c0dd81cf1ba107b633181ec8b3319940dd85991a5d07be33181ee8b9b198c2e641b58cca06d20ebc1bb0cca075a0d9c665036507ce0dd86630cca07cc70e45b78376199433185b68b2f19940dd859687e706ec331866507e5079e0dd86650cc6079c6fb459d837619942ce46e1837619942cc8d2887ef19940dd83f683d719940dd81ea83c719940dd81e2835319940dd81a88adb19940dd856d1a09078600581e08c27199433181bb0c25184624c861085b7126416d441f8932107a20ac4990829182673a86088be739d42f942098af208221efc5791c9e0f7a36ace751cf117fe73a8e7a85ab0b4c16a8a908a572a74329852b099917762ee8553091a0a742ff80088da705a40a046d1830e0e3c16784c888e711cc54546cf830e0e3c16684c88d972a440c286cb10820d72366c49512962a3c17684068d9722cc45a81848d9302e40c346c7950e14dc59283ba8d8b343c13e8d108d8310842148a9c8d7f2a4404a85c107ad))) (q (q (ReplayFast.packedGroup 6 0x2a3c1b78ab903991dde4e389e913850dc66ed83711bb91dd6547856500be0d923b8ca850232083216cc47105b11dbe36d850a8ea721a41f8472f8ace14444df47099526195c27246099a760a3c69c41b38c1206cc3788cb4836706cc66646f1997e33045728cac873b37cc6f8839d11622a42230c6250cbd115e5738224836311740d8445588aa118422b8a9c8dd72a2c40b8709097d1b56434895b13de27344e146c39526086432246a980d201bc02380c28d4f270459889b88d2b210408085348cff075c334ce351c6e120c70c85bc8cb72a1c3b086c30a09195e1ce88ad152118de750841e8bff22e44a589268be7343c13c8d10850f27bc14345c3952616c439741e98b8607a46878d111a0e2bb467c44d99526134c59f84d887bf0f7c2ff41ed87be17ca0eec1dd03d918260d98cce8bff17fc30442b78bfe3a220fac2b71c62391a0f7c1ef0cc607d46e1462f83de36fa314c1ef1b790ade15b86d48413392c104447785922a441aa87750ee211da2b3c567151d0a3e1478a848bcf21543bd459f82761de2211c4ab0846060a20dc13b0835161654885c10c5d054642381508afb1bc432d45798ca22a1a2acc9ef151e0bb42b384e286370c6c31444598bae116221dc43b15190e5e1cb82c707a513ee27d8a8c86270ea417583128a5b14b4545434986922a32295c5bf0b3d044604f81108a2f21c4437818489fb28c426a44b990962a32253ce490411124e4b684c481ef2a1401e80f688fb0694272446592da2a4a20dc137114a216c3bc43ef80b6044a1e4c48b08a9032e0658a848727044455b811285e30ef41e2402180462c8424a801d00362a2c3538a8504420bc4010814d151e016c10d42f18142044a152c5790be5008e0118a8684bf2a2c40b88710e0e041a111c8691519085e3b7877d153904560888ab90229011e023805704550836542808f086507c671a81d78daa391415b410781c612fa07dc30f0d6611f2037c06d00e608aa034c06900de08aa077c7650cfd008e5848747004624a4438886f1516038c40b852c81cb016c12a4023804205342c7857d08d60fbc011804d0df62a2a011c22b00de03bc29780230435038e3ce879b030901ae00e801b002a0d6c3344065803a006c0978a8480432a2c2c7857d00422a1c37f86fb0099018e51c84fc809b2a2c1c9804b89822cf429340218afa163c3c2858f0afa01ac11380fb19ca1b1412f8cf900de30f4139827b19322a1c1e383c903222c243a385851516349435184b90d421a94353839318522a1460c8c030ea6041c010849512260444089842500c22adc15086ef0e9e0724343879b0c0a05c4301804b0ede11940268747092a2a143bf81890f0218da026c04d0eca088c3af87590dbe156427182170a2e26c43c184c6809b1a1c24a87470b0a15f40c4878105520134747836b132614d434a82d501c901362c28b091c8238b42c78cd503521bac6708cf11a0e06d40eb820d19be33b423c8d3103ca07bc6818d191a5a07740f68dbf0d6a16942d684191b76375465684a5039e37ac0f081f1035e106c2ef87471be637f42f38de51bf6384c2f685790be63ba42c88ed70c16371c2db85b91c1e389c71c8e49041217fc7438e951d460b6c14984a70d51012e5438747151616142be8a9d0dde195c292851f0a562a3c31b82f106fa038c27640218afa163c1e4806f16122a2c35086a7020e0644035827b04e6097c11380fb07261d4c54286a50d462a1c00a8747125e11ac07b80490df61ddc0108491151d00860888113084a01840108ab709ba1a1c150879b054a07240b8804d00ca181402580630c060c3c1bb84930a560ef4363876503120dbc41f82f10a691e161a88a848f070b5429a44a79c6a181c1cc8e0288cb39fc3bf81890f0239fc542883f0a6a25f44bd89810a02012407b846708ca129a3c0c85310ae10223bfca85150e1d9436380490caa03dc2338a8c8efb376c1c48ddc8ef718e441f85348c6f0ef431b87790a6a2a3454882d508d20f5a3bcc3bd108e14d23bbcb090b1e15f41e3825f00de01ac3a3892f08d60f24083822701f609cc13d801509020444089819500c2008455b82a1054a0134032804b06ee018a083c117020e04423b7cddd1bb60e14547438987122a3a30ac61503f91d4e54586a50d461d4c54347578922017c0894753951621bc0c2879b0e9f2a2c377881709b91d1e458839915211cfe43781b88e7b2a2c260852716790c1643583048e7302f41e381868e5f2a4c2628b070a751c9e35286a305f91c96387897113711aa67208e45056e1b547418e911d42107c2dd82b30d511c46329812d02660e3a386c0bd030d1bfe113806b04591b4e67c84871a0634620f1ca851832078a359c93715191abe43785348cd30884334435b84ba0d6a342c5b50b411a0627180b509d519ee54985d703f6150a335c8b7117606121d2c3a505860c2c34546319516061414886a3097d077e08e811f03be0882310c5310d0111e668f847919f2340a28aca8f061e06da26dca8f039a2bdc17d442385ce0e5c31843f1915a1aba1f0c67b0cd60622134c26915150f465468533015d0d2e06280c703050b662338a9c85af392474a820905a717fc74341ad95e20f720d1c1690ce905c635286a30309043654882cf05b1035e0858acb021902ee235893707b900be05d802f1422) (ReplayFast.packedGroup 6 0x5564ae81548d63029c08946958d62089a03dc05500f5168e6728ced0b461b4a33dce271c7110662d8867a84ff33942cb85ad0fda1062139c5c70b4e150a138c27304e20dda13acd0f1a2209fc13a45e790ca04f434a4461827a1e8c23045c9826e04ec2f341ef8b9207ba0d7c1af03dd17362e485cc852706bc2e641cb8526072a2f4c7f10bd120363f88e128feb1fc470841b383661fd20f2cd3303c91fce66587f28a9b153454747ff8df61ffa0a3c517028d03d614780f488c7118c54542bf857e2a4a239c47315151ede3db8a9284bf21bc12f459f826e167a3cbc28f101900de06380368f0b03143cb472f868e1cba36dc785151518ee3cd89610db618ea0e1c15703851f7e03987de900b2014085480b8dce202c54e415d82360572433c04900c2190a370c2010112089a2b5c0890ad5131e2638e9e898b16c426244198dc210622cccd190b5507762cc81dc8b73252c2dc486385f2168a430c93710d224ba42fc94b0d2624b220dc86f08351fde6f387f690bb109426e485b84420e4a14ac2950ca52166351851690af121c68c485580e610221d9c4910765118e40c846290a30adc74a484f9b622a345478dc706f61fe2426cdcf10651b4e36982631a31211e06584be908b24dc4348928905b1224416460995261754304413182621c4241ec347099520ee69881e4907321bc492825e906f33243f94835937a2d444dc43b3876620b215fc5b5057d20ce6f287f683830a640e0468381961d4a2bac6830ae920c62cd82f8905f07fc100818286c3015c0398360903b1254222892e8b1f07fc2c7881c86130dcc184482d814e101a415c2f919dd1e263c489bc893f0be42d24499847a0f3a1fece2d1c5e10b424c42b387fa127c15948299b76373a24cc9110931209e6f287f71c191f9654782e106e60952369ccef19f21b4c68187e4881b38840f843cf8822103417083ce904b34b40ee482185f233bc68146e58822019c372481f85ce101a40ec201102a060a15ac96d056920561738520901f0a34360431b81420e4a02cc059018e0c6a405c297021d0f4e1e98182806f00f401b48098156035a402c425097d200e03080fe8fff1e8425f47378b621cda2dcc93710d224c2239c81b08e62ce426045b78b6e079c2dc87fd86f636ba3fdc5a70a751fe62d985b887e72a2c3cf874e837706ec1f98e19090618523ecc14d02811f5e1d5845f0c591efe3d1850b8dae142a34fca870de6273c32d421f8756087a332c95b0c6518de16986368cc701c40c34645885a061c71684271c5d18de74a8e831d463a4431b869e81db38b4717842d01da0d521ffc3ff101d09f6687827d1a2118261d582b08b772a4c1d08644898f267c4d08a9e88f718540dd82c91c050f4e10d83d2873b16ec15941fd8b8a28b426341bb873a1efc3eb860903fa198c0dd866508f6390a35ac7d70f7e1ad22dcc39d0b71073e3eb87bf0c12073a2ccc7bf0fae16622f4c39d0bd10ae61ce82b883e70e743df87d70c1207ca2dbc7bf0fae16da2cbc7bf0fae165a1f9c39d0fae1efc30483f28b3b1efc2ce46e18f7e1f5c37043f78f7e1f5c1fb41eb8f7e07aa0d4c7bf03510be63eb82f88adb1f5c3df856c83c31f5c0f0400b8fae002c6718cf68c270e743eb87bf0c12184a149c7d905250ace3ec82b28fef0e746fd47f58fae33823f9c7d719bd1fc61ce8dfc8fdf17142d884d282470a54091811083cf1f5c1ce87bf1b8e079a34fc7d905b61a7a3f6c26319f11fa636f86968fcf2a4c15881ff04351f9668d8ce50b491f8e4e786fb137509d613a8a9c894725b425145ab8b5607723f0c495129610223c5c14d0f151f7e0608093030d1c36038803f0e19123e247800885df212c17747db952622b427e47d99dd2178c77544799a1211e213ec27d04f2061a3ebccd519ae1e8654587a08997133c56c84ca88df11bc54647d585a63a523e9ca930b620934266814d043516b62d6841887a32a340c3804107a116be16885af099d15361878377153a15341b747d18b7a18523e4c23d07320f8a371c4690dc51f1e3df8c29024207aa3e1c1850cd614d20f1c1e30f7f300c0658c048f7b24dc08085448f7718a46e9471f916e1c7a3dcc86710da06123dbc5d9073216d41264273841e09cc1bb42ef952224dc177457d90d615f2291c097012a148a1f6c2ed07d91b8e54882d10dc510d6166843515b2133a24cc42712161262167c187059e09123dac2ed0bc21bd225bca8b0f2612da3d9c1dd1a3234b23d8c40716061022172c23d05ca10343d7c0a1030d077630481dc8833182420c41e58c1207922e4c6090b9106be30481ae8b6f18242db41e78c12079a24cc499030d1d66383881b0eb114a629985288f5b0bb42b7808509c51eae10d824c860f21ac183440b9172102a033c41100ce101a3d2c265031e108a11fca93115a08fa3ccca93117213923cbc2010766029c041479582a613dc266479189063862337cd1d08f2121c337478f875614e23c6c05f01fd1e2e2e082268f130d1c4bd84c68f0b1e1c38044d789ae3a3a07ecddb1bba03f41c047838a6e1e0658b85048eff055c26347678ffe201c54f47638ec61d9c11b477d80d20832236c46d0aaa1bb604284ec80d7023c0354461825204e437686bd0dae11823bdc96b05b90456130825b1539027e04f81148ef321a449b8544839b)) (q (ReplayFast.packedGroup 6 0x24dc04d8545125220040cf804f098a032c3c38091108204d437d81790d521e1c02f8495096202b436e88170c6a1f140bf811e81371b9c45788ab072203ac40087870096024624886a100be1a8c065839102e212c40c7837e809f1b9c190830f151a03ac5428873023a0fc445687930d42131424a805f02661b9c2af81510dce0c7c1878a8d064221cc08e83f1019603ac54288ad098a1254350809114ae25244a286a30d4a097402f855f0f26067c40089370186066c2d884ab0eae013c3f58391108204d408f845910ea1f2a027c6a100be032c2af84b10cfa013c04d87050a6209120a8c3ed02a104ce3ed85e308161a5c1968167026505462ea82ed076612aa08ec11d152504ce25582210d61047e32e8891035504763738a85064a030c3d740eb8dce0c7c192830f151a0c8443980eb07e22a4c07d88b10a4a04ca085ca8d13ba12e2075c6e706421a8402f8a850d4a1a8c065830f151a24dc18f832510e6030c2af80eb115a131424a810b04761e7c0aa80d30fde20bc3698899031e053439b817102a213242988535026a12b41798367070a0a7c133410b8dce0c8407588ad098a1254350805f150a1a9435180cb061e2a3449b832510e6030c2af879f0f5e0bb431285cb03fa2a1435080cb0d62029c3828119023a047c085838f053e076a0fec4ab031e05340b381710d2e21042f185db026a13540fe853110110dfe05384aa81d71b9c19086a100be2a1435280cb061e2a3449b831f064a21cc061855f152620bc3c684c5092a0dfc2d885c30da6144c2fd85f5031e053439b8171091e0544268835105e604d40758809870a0d9a1bfc6e701860c9454287af1525013e02f84dd0cfa1094110804f05c6171c2e7837f06cd116608c822107020a6617183668123017c2af816b057a057414c84590bae1a0408c80d70122061a3d7c55f07da1b4a3d6c5d704991e36080818f0da5013e027810f02360884052c38f05c613b2048c0a5033a0242373c05f0dcd1d5e0a984f709911b9e24881b68c4b2a4c51686248d870a34117437f86fe1b9a1ddc89707751ace0ef83168c4b18942694621916222b417f438b829a0d421c0c38b0701076e31084ca8123024404281da895b12b407583508cfb017c42e810e8ccb0bcc1b2461b811e186a2e9c3730ba5055645681548c6f0ae42f5427186e60de41384209905e1b0a004c29f001107d6426884f1c1a16f47108e35041207d431b433f91460cfa138c27704e1174e170836e8a6f228c51a88f905dd125e2e9849700111316439830f0d6624ba22bc28f08ad0f563b38536846723e41194133905e1312061c55f05aa030c549813310e60c841878a8d115a24dc1f88545125e04d454280cb0d4a1a8c24a805f0f1a1e7c14582ed0cfa0d9c110838b0f5e1d5a1adc5170cc90c5e1ad83d5030d04ce2af849100be0bb41b2412d825a04cc0c3423391ea08cc32a831689fb2a4c3c984fc88af115c395442f951a21ac21747ab81160892258c85d02150cfe4a586a109510cf625884ec8187030c19e82490a4a170a19ec55f00be12441768364833b06744454135826a2a3219ac8010e550cce19983350d5909ee19e833f0d5909de13d8277030d0e2649b8869125d0e1602f8389070a202a370c5d50f591aa602f8299101118e63b3881109b914a608f81948777226c54f4317862e0eea041c201010503e604780f8891f1a94351863887ab023c35443938baa1a5a17fc1fb0bb20932133c5d1091d09260ff8201095507062ec87aa81871bec0618249151a2a1418781c08493221c12482ff115a24dc1c98873125e12541ea84250532099a1eac887126e22b41c98873125e125417f8a8500be035c056855f0f0a202425583d507d9066e0cd81ff02ce1f62133ca850abe1e14255819b03fe0fb454280cb00be1e343ec86df02b2099c11080ad0ead0fb62ea83ec8727017c24881b6813f046404f4249950a221c0618753151a22b407d81c180b2157c3c2852881870bfc44980cb150a2274449879f150a032c2c9857f0b12164417f88ad126e0704212829909ba0a3c40080c304920464023839310d22072124c02f112a12ac04186e1015a0924259824f0dba19d244eca8d00b20b1444cc785030600bc08c80a10ead030e54285930afe16242c88785018600bc255889481870d840478119014201bc06148958922017c0db41c1950a032c17f81c08f1b02c405b83668817058427b867484bb1e7c312840a83bf097444441c18b1217d42fd805f0abe0704248878d01ae02b41ea856f0f5a077a449c79f102e12fa447c34b02b92026248880885ff1a8417f488d86f2136a294c2c50a52222e0cd81829113054c1a848878642122c02f81b68223046408848859a320792441ca8518321f1a440cde90bd111ee2d6848704fd07ce0f9847a90ff2a4c2ea824c8f131e244dc44b9897213fa43ec043080d21ee07e819106e121365478dc706f621322abc3e1000609f20eac0a70aad072e0e581d490f321a44de45b98d4216e243bc0a1022521d6056839290db16ac24347e79c6a08221e4c0c907911f3e3178dd28cbf18f432f4735963a1f3a31cc6390e6a06120aaca2d02a91ac606286b08edb032c3b8440b945a102a10ec5d50fce08723b5c76b0eda2a7a3fdc1a90b351fc66f487f48f47171c3fd46d38f0a0f4a33fc6070cfd) (q (ReplayFast.packedGroup 6 0xbc2d045b38fee371c2d942e982720ba22c1c84d1521157654884690c411186548884d105d0ba64348a8d05d22a2c39f87a1102e1374147885d0a2e21a4546858310e6157454384610ee22222174c59505d220ba444ca8d0c3e083c2488258827304ec093813915161c1c0b881068a132a4c2d8887e8a0f141c28448878baa101a43bca8b01c6118a43ac6df0dba0e4a0b1c16309ee139a436c20f0399217606584be90af38b44848e2e8d0b0e6434248539b8e2a3c2ef85e50ffa18a2426c4690585202e4058a8a859700641654809995a1294404484785f220ea2a9c8a3117a2a442da824c8a97152c2a98a9c8a8f151c2d244998bb20e6424c47738ee61d7241fc707106327bc4e1481f861e174a28cc873068e14641e2481d8cbe061a36ac7070da914ee2d8853a8bbf177c6e38dd283eb0c740fa481580be157c1b248118306086c40f4589892202ac17385888b37078c2cd480b8e0e15c2208c0b101721042404ccb5106d2016692883a8e1b145c17e87ac843f180410f43d78e1a088405b83d6900322c41d5854487db15941f647a9861e1ea23e1c853107e1f0a3f6cd071a391fae32f86e48aff21a42bf47e98f622a42349ca8f04aa0d9c2b387da860711a42358a8d125a0c0c4628692835b2a441cc85b503591f6e439830f10691a162ea868486b727bc1ad430580aa0d9a07fc185060a03fa161ca91012a16d416147c98ace0dba3d7c92b169a24a23d6c70713de26e2333c8010cce1e2a376c9d50dd91ea6299869a8f470d1c29989be8e8316c43a0478f861e2a3a283cb2f0a0d1e3654587a10e0e15c23c0c54b09e218d23baca8b0d4214b2349c693060a24aa3abc0c90196249a37fc14d002620bc2d886fe8dc71b8c54847458aaa15ba39ac399047a104a396c18304360b1616288148e2f17542d04107902e041a388c01d003e2a3c187820f05c615540e646f98ca61332085c65102150d36093830506991bb643486e78df60c6a369ca930bfa1e3a319c3bd0c65093e451886081ff19ac127405380a603fa256c4ad07b91b1e547849105da1dd20dec9ef03791aee1a3853306351ad60278a868d1b0b2471a434d8df20d3217ac81705e919f60d2832283eb0e840fa466f851e14fa2c9ca930c021822102c2ed0c31080e1018205095504c609885928a8f078c2a346658d6a2a1a148c2ed052118fe542834b0ee1187e3ca8af30ead179e2b385550d4d0fde0d981b5193108ce1198a8683bb077408e43c982520f2212ec3f704b907060e08a92843b0874549424f92be093a2e9c5d3151d131619084c485ff0bfc54945798f462a4a139c27315250bbe1778a908ad7187c54542e986160ba229bc7350f99128e29b8a9088871254332404b80962a2a0fcc1f90ad5106620c8a9286c704dc2f342918bc210220a3c04901e103360668321151d03360668a8d061a2a3a066ca8b089e112431f8707019a110c2288a8f05da0c74251818f0ace0d8c250897702e219bc40d84bf0f520a440a385788cdf02ac402879e89470c741908707061a2a342518618819b0334542465f86de00c41b242c385862a420a8c151152519762b389be8cab2a4c41785ba896f2a2c40080cb096d18d62768adf09d1189604681f9044d188654882d10b090b0e16183d882630c84547412b8e2204c4095838e8a171b5c28587170eb916e645185b8822b07ec08a822c8c3f130459c84be86370c6c4de42bb85d60aea1bfca8f0aca017c1bf87748953125424284a88bb7258c3f145ab945a07f2174c2e90575164e5478485036d0c8e37d83228b2317142da84f88b13004c008821b0bb2101a2bfc9cd0789151e6568a871932129441845318dda138a269c6fb150d068e2eb81a2849f210c396402f951600bc3cf40e593de25b434640a5814a061a017ca8f09222a2c54386ef0b2215fc2c4859309a6131c26e828f005e028403782ed082500be5458a870dde134c26e828f098e211c54287850ae22a3c2c8857f0b12164c01784ab049e03942a380170d6614c22a3ca8f0922061c02a81b6849f0a3c12784910156057420982e10d65093e17684910a8e104c05687450fd2093a298c5310b470bb423645318d7609e444440e5951e12ac24882e1017202f407283d289a72a2c40b4245830e0b3412244c795161e4c30f40f3950a010408d80f28973025454244b180721c52256c0330479123e5428469007a11d222cc187041e0b8c0e643f195161c1c2b843e3823221da1edc04908e90f56545863d0ae10f2636c865e85970b2c3e443878f5a2a4a1c2c8ad0c422a4a1bfcafd06cd0c6e5aa89ba835b2a440d683da85f333b4684866e85570b441f14267890a0bb4033425d83c616fc65a883719de15b442b811c83fb2a4c45684d283eb11741e441dd8b2e21b20edc119063506ae2638e9c833f30a4090859c83371e841174197951e0d9c580825482ff2a1c15586ef02fe1d9c3c0417f950e1bbc15583d482bf0e1c0cb415b952609942694155894a2a1a0a8c79f09c903461ca80d0826730645428c29024209fa031c93900c5047e3d0874e800f056c0af8006823b078c2df8cb5106e166c17c85a319ca165c0ee87ed0b5503ae00a8017003210e2061c7a10a59026e6d881e30b7e32d441b859b05f2168c412827f1b7207d2048c6550d8d013e373830f01d60c845468a8510e6) (ReplayFast.packedGroup 6 0xd5c1f1838081470dc4546837b151d026e07e8a8e811b078c4048c9a80e712943fd849e80e332b43dc406d82aa127a018c7831b8e373a016ca8d06e611ba013c2ed1132009c1c78555040a1784545802d152601b4439830f064a12ac1908203151a086c05482af0aee2a4449b80710922015442e80cb0062065a036c49100d901c636686a1108d01b61768899004e0e3c2aa865e805b0bb444c8027071e1554102802d0922197c18f888f150900b62f08a8b1036155410282ed0d4200b443984ab019a17fc0c680a90fd2230c31e869d07aa11cc036402d95161a8440d8555040a1c1c2b4853f08e61e9c01688ad04ca01b4548818b0152108a016c5550bc20bb444c8027071e058c01684850cbd00b6350865f092a12a44968a8d08d6083c1a4802d09b501b614787a70d42178417688990aaa0814456874704ca2a44366818b0b82108c312808d09660f641818a8480cb032c37e8a84804f17845458707004e01b4039806504da09a42b8828f0f421e4c117406580ca01c40648a8480e301942ee802700e2121406680a30aaa0bb42e582050f02048c08986c100b617e40df84551509009e03280a3090a0bb42f084130752112c2aa83ad089a08140df829115161fcc0b18027150a16e41b44027951a1ea4013813080cb026c54287f300ca228c00a85e105da22642aa82050d2e058c545819b02b2124408c82bd034223bc27e806b07d607e40c184ab05760cf4345837d151a12cc341873904861bf20d0c0650fe6228c04d819b09222a2c3838a850aaa08141768781101a131454681a101961bf4091829d00d6203c3b641a1901a2a345458a851146188c293828f00d618fc1f582ba83372a2c383894b106e15c20acc09b005e2a142aa82050bc2046415e821b02b1026e54285e10aaa0814549826d02320af410d87f680cb17840d08a8b0e0e34941768555040a028c3f983f109220a44038878d15263b540398d0f195a002c61485070f721b640f4842100da1bd43a38e191c821e1c7018065085a226434b82a91d1e2a1460c819f0ad611e441d81ef150e32642b684a50f66177c15c85eb052a027c0658683096e066c5468db104fe36e43e0841d0e5a18ac3c18e7f1c4a0a9471c860b01350a562128243052a131c361456b90561a64295419b897e19bc2b5819a857b124402d82bd018e2a123c6c7b500b60af40638a8487e31784136878d00da01cc1f8478d8fe622b405185e105da1f84453426d95262a2c383881b0d4215ac3fb802304d90fc654583f10f1a1c1c1348793051e08ba3c3c5e105da058c1cb80a30aaa081400a823d0aaa0bb42488786914f2a2c1f888378d42188a3f9c0a3002a155410285e105da058c5488397047a12443c3c41307360e8a23fc495090a24ba1baca8f06ea11fc1b746f1952607ec2e140538236014a0f1c1e3106e1fcc378859a8e031e1c38048a590c61ecc38688a184c620922c2c45d0b09227664c81a8913732642d248998aaa18d244aca8f09561b1a15fca930baa0afc40b80c2912714b4543475580be1d52085c10b15190bbe2e282ee8767175417683b28fd30c3c54680fb09521fa2310c3990baa20bc31048919526175415f488b85da12441d148899076214a3dac21b0f69217649487af0e8e1ed21d1ca8f09560e8c0c1484d84361422423c60101a9146e42589370a35209667c849e899b205c3e24309859a0c22264c4cd15e6132240aca8b02821e7c25f480d915a218214ac29d05291fd638384be8f8722b454985b1070906a60d488370fe61bc43fd47b98a0e32d43f9880919361fea334c1e10cd11e0e6f587f48c5f37ac40645e99bd617a22efc62f0bbd1cb63178dd48c5318a42ef47198c5237520f2cd1b03c91c3668d882487ef0fdc67846ff87ee33ca005c3f7001506ce0d98cf08db306cc67946658366002a2d2c6650b4914ae3328cee83c7078c29545bf83c616fa0d4c1a90a551ad63e181848607117418145538aa62a4a083c10715150976123872c83bb09740ee421f843e2a4a29dc53b152516ae2d58a928ccf0a3c33342c586160b121a6c12906991a3600786fe8cdf032c337456d995a2a1c64c84a5185204842b6466983d2211c0d745978de615464ea88691375141e0d485be890f34941498487001607a46788ce50db62a1a243c1b303c616fa0d0c16b034111ee67c84870fd911be166844688671e6c3ce870c882f141c54343c98b2e11ea1b5c783150d0b0e542843308de14ba0efc1fb03bd067640a8a8e82bf21cc12383231519052e2a8815e828306745478141150a052c0b8818f0f0a0b0c3768a8685872a3412386c6836f024c1a8419d826e04ec09e81410e1904360868a9082830504542410d882e04320a0c141151a0394543414186d606dc02c8a9108d20e643c28095058620bc0ce81830e6606b40a0823c86d70f240db86b5151d06de40b8a8f09220c3c38389ef036e0daa1e4ca8d01ca2a1a0dbc061036d0ed6303866886d32a3c24881830956016c1f183690225052e4b687ad029627bc38389bf0d461c3443787a707921b641da8719150d0ed63ae881682b307ec3364145915a0ed20a0c14502b20502325c0490a010efe2ea83be8a43381454886070d190cf619e8520807f2a343dc864a806300c401f82bc8e8f1d1c32b8a928fef2a4c2d881fb070d18862da85a1849a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5220fce2103e216142d485bd0c2a185c29f841f03950c5625681ca814719e470c80a2828720a438087fd104d028e051814306291e9e36f85588ad33a3c15485688b3b1fc42ce4073950e326403947318e621c9c42247218ce618bc38787208f27275412b464f90d2193a3c6c87300591e1e1a3802c87fb3a3c1548e410a4219ec1fe41af835e1e1a03dc11b00f51e1e72085df0c6e0a943058553039612b420a87d5094e19646e3841c8e5b39042f487f10a420a943058553039612b420a87d5094e19ec4138dc7105118ae73f82a90ad738647018e41083a19e415c831507fb0a9439643159c32380c54886590ad618ac1fe407b80820de403d41dd862a077239cc7690eb9090647882408147380c01886791c062a4432c856b01460d5234cc7fb03ad167638c88270cde1ce21cdc08d195a16741cd4611817e20721cdc39b0d3220822fec49105da155423686cd0f61116e2aa845a8aef0f8c30886fc881b3864164840c867b19ec19e8576883f12b42fe841e80db1dbc03642db8c46183c16d81cb073a107c1548ea08f0705540eb46ff951e0154446457581c615d40c2400b8dfe002a3c0c89d0dfd075e20981d7104a1c323b7c13f08f609f226fc4df03990f2625383c88ed7196439c43c987be0f223aaccf90c991cb630584a70e591ce615284a70ad11cb63ea8553082a1c8625681ca8e03056422a42c587620b122dbc5b70f2215b22fec2a91d4115a63ea82d30ad210542fe435d92fa25fc1ae42bb889a209c380866f05751c6616485b68e2f0ef416e470f9d42107a380c2c90a4109a620c82688bc3104c0f242dd81c60b7215dc2a5094e0aea1e4c8510c1e154c0e584ad0552105215dc7d505a618bc20a85e083bb0ec415d41cf83ba0f246dd81ce8c7b18f454542db9d4a0b6a29fcea50a7d107e752841e8c5f3a8c29f44159d461052311ce851d21185e74186168bd336ec39642b39d560aca2a9ceab0aa515a6755856885373aac14d456d8bd215b215cc2b90ad917ae44085ea8bdb17a42f545b78bd217b223cc82b08f116ce2d9862e8b1316cc70745639066383a293c28f0a4d051e0a38a8483b310940ec862287a316dc547419b81c6066a1a7c34f07a1146e28d8a8a8013158c00443b380aa1a4a16ec2dd0309081654783b30b12155410282bc8deb145c14846d99b8a1fe2366c0a101491b0e022887c8d3b1a7425546c19c320b2432c469d80fa1a5a2bfc9630afd11be70c846e85bb1b5c16e44d5952613945a984d484ef04fc13b452985da197a1cdc5291a0507561cd81d4852b259c14a468b92c62242337c2c90cf5199664c85b702a909fe64c815504fd09de23d8277042d196e0c280e30dae14da323c2ed0baa13ba22cc459151d15ce514857283d7339464c81e319da07ac67288a502a918f63cf84628c57388423d88268c4b1bec323434f951a14cc18782cd06e60d3a311c0610ebd187e4268a9284c71fc4131813f08f609f43d94611884a080a246c25f0f5903b61648a91091a17cc0764575820215d20f2c88511420792306c9630bfd169e74285a68bff273c37989be811b16fc04645fd873a072a2fcc16109ee13ba2f7c4c30bdd17c6356820d0e41105675584148bdf12f4223410b821610f22f0c4ad0395028e71080a3104d17760d48c988b530aa416945859d06161215bc2b70c19169e15b8e9685a70b4c306458585a63a5a2bbce271c7515b671285ee8ad7389471d41e98cca07a2005c00b03d107860f081e88ad33b5430842db9daa0b6a1ceced50739154e76b86108a7f3b5c16d44ad9dae0e721a9c4ad1521066e17e819a819b0d4c066420984122a4a069c0d31525057e255815e85eb0bd454540098bfa0022181c3031521019635080648a7322e42a943f187e22a4a295c70115150d36352834c883b1074547452983c614aa205c56508150d0e1a186ac8a430ae42f6449d8092127204fc6a10196027a28dc6a1103214b227ec6db150d136605387b0898f30640cf406d80da16b21bac3750ca512de240852888ef0e041b343cd892a121406a4395879a215c1ca440f952617dc2d4840e872b1dac23b42458b620e5412244a995260eac189882f0a110ebe1d583af09b112262d8861e872b16c43ca42e5872a1224172448d9a221f74687413f803e007404d40a3827e050c051447b802a005c04d44738a362a32230ca9103fe0864230446f9522381416487d088ab16cc706444d906618ba225c6fb13aa26f221ec9cd077a26ea205c40b014900262e7848d001110763e78262806336e401844139056218a207c5d50a7100c6396803081a708ec069437f951e0bb4248837e87e307ec3db43eb8baa13b21eac46b08ba24ba148c5670aaa0a421dac8ad143d0ea628e84da86e30c1c3cd87bc86d316c435942638fe21aac3c14189894a20ac2528d2503121b6a0ebc2630f65062667288a48227044c0eb4091950e277432d80ef012206221abc011001e003415e40f9950a046407c433d8906386471042cf8f2a0b3a181c0950be10af6547855511150a5638789ba85231c1c4dc426d90e611ac21e892884d311ec67282f8848736e438c420380c21d520fccd25150e129464c81330db506862048b07081d066e0c281b90edd058e2c28a9082b336ec20e412384361c5a089c3b50a4103f62e385a70b41024e04987aa819b) (ReplayFast.packedGroup 6 0x6940528a86808f13f40238089150d029e2c68674814b1bec54280950aa22a3424786fb0aa22a34542879f008602941d2882e814b1c241e5855c813305c41e08001105e1392044c1530f3e2a1427e881701d60254021857301d20fcc09c81a50b22089422b82790f9a1b5c3a688590d4d011e542879f012a02242da8a87013205040b08047051e1d3a023c093008e19d2044c0890f3e2a1c40b852c81331e7c40b852c81131e7c35186a501320a2c069823b0cae247c044409982c2157c00d80170d110226543855d151a2754143406589a6149a023c57b0b1a021a021c0991a4a010c72085e11b8e2a3c0238a5714aa2a1459f85e302122a2c044881714aa026402185e114ae011c70c8a51148e2cfc2f180651516029454782ed0aaa124432f85fc814b1c1c05284a109ee0cc2052ca8b151e0bb4434829109221ec432f86cc80cb2a447018a8b047e33941fb8a8f092216ac73f81fd14520aa46928e4105da371c5428e8f1016160438388690d0603ac6148c1909ba0a441be8121113a07ac32f836505f219a4030883b10a6107405385a30d2e019405283370dbe076407c857702de01244d483bb09f5029e25085bd0ab20e540534109951a36c430b807506f6339437183f70b5604245468a8b102e2a3c17685550e0e168c26e84bf051e165c4364109901630a460c8121113a07ac17c883b04cd029e36f875e8113010c3634065915a2a3c17684910ea61de44348065034e0a440524069950a13dc0a9806906a101f635b87a70eb101d65468db106f6121c2f24045835232b425286988087178452a8a57151e0bb40238b3f0bc6011419280270d2e1b7c021823f152203a403a81090f4901d652b8a8b102e2cfc2f08047047e2a4454782ed0bc612443d880ad050a07441b084dc80872a1c5478045061e295452b85e308b613d454688731516056c24885e1167e1fbc40b80e90b462a1434b831f0522010c176851b07e61bbc296828f0d46088403e83a3031e01d43338185044e2a4404b84c505ee1ddc0bb823480fb022405386b1045e102402a87de808b21cc54785e115160a441768b3f0bc6205c383857301d626e4248804515fa1db41b38055071e0cc2021c8730bc2295452b8a8f05da178c54580430e0e26e4248855900fa01143618246808b21cc5468323150d010e176869d00860114248840682b722b45488a8b0bc2295c54782ed167e178c0748265031e04240af8a8682631d3c54341098922136204cc099167e202a075c28f04de2a1a04cca8f01320c345468873026217841e289d5150d02660988431150a032454784850bc20bb404c805b077217b41f182550ace083c2508a8c8133295c0988431151e17842f181090ace153c2b0815b013212843838a8a8133171454782ed075a2a140648485151a185c07582e5152228b41898183029a1b3c37e80570142023c2048099101e0892084c43114aa2a140648a8f14ae12142f082ed0bc60d940e6865f09da138c17280bf0fd62a4419d8187037e042403a807d081218341d7415b8ace295c0988431150a2a3c24285e105da011c59f85e3075e1a3c033815b09421cbc546843b0871056e385870302b504c621885e314ae295454782ed150a032424285e10aaa0c8409881cd0772197c34b82e509da2a4405f87eb0676061c0df810900ea01f420483af0c1b171451883c68863178c52a8a8f0b46183452a85e30bc2185452a85e3151e0bb42f08b3f115a1fbc218461595222a3c17685c1086314c43ca84310e5d183627b85e30662183454345ed8de62a1a1d6c3ad10591786545897712f22cfc0b8857280af015c42a433b951e12440d386fd030d0cde54580cb151e1c4c107833b066e1c1c33d86f68b2f1db454645739516205c2c042679cfe1eec70c82668adb2a44163816284d71444135456999ca05540f2449b8dd20a02144cce50a0e06cc03882f9195a2a1c64c84a50ff61782133c679089a15b415286150ad108d654586fb14a2291c59f876704ce0a2424d82350ae516063fa8a8a8a931bbc543447f811e0464297446d824230a40f584fc86c31c1c54542c38eaa1eca023c047151d099e31c8a8a808f011c54341b795161374296828f0e29011e52a85e3140e011c5458b3f036e0b0c1c9802f102e1bbc3a7828f01d22a1427e878513fe28241338a8d06c21a742558685031e01d45488631126e21043f7869486c3178c52a8047151606dc50382c305da11b4248865f0149099e1768491061e099a161c49105da165c546826710e62bf428c87e306ce015412242678ba614c41e141b79516281c59f85670aca179c43788710dde1d3c40b850b0c61022e04581b680d3020433a4047950e011c14783f2808f2a1427e808f14ae0bb450485e300d213f452b82ed04ce16542c0806f008e12440d0426781962a1427e808f14ae0bb450485e306c2019c1338495124e0ba411740698a9216542c0806900de011c10682c303422a34434847e8a931244033420d841a1df42c0854885af0cf416b43158faa0c522d9c829089a1ff42d9455b8bd61aac2f644978bf6156c24b4073995a01ca317c6a30d4a05c41de88430e3d0c56317867306291b0631783158e1e0c5233dc28f09b918de74782a90e41185e36d8a868c2b129c051c6c1014516f631b876a8a7f148433d82a5094e182c3ea8553082a)) (q (ReplayFast.packedGroup 6 0x5b6017841882c300bc3044141805e1f4a098c77b1525044601785c2821b00bc11c40c5805e0aba05cc02f0a8502ce4bb8a92815b230c5494099918a2a4a037c8ad152501a64b18a9280cb00bc126405792f22a4a01cc5c10da100be0178a8a80672a4404a81a6805f13f40178a8500ae2a4404a85b100d2026401c818d04020e9c54386fb0aa219f45078a110d4a06c403282ad014a021c0378187018a00ca01cc09900d200bc01c86a30d4a19f4543403980721e842b94039813201a427e802f150a015c54880950b622a1c37686fb0aa2112c2ed8a0f142225dc4bc856702e206c403282270f16021c0568a851522025423a85b103060d2c01c847f059e061c1c784bb014a1afc2c580b309d902b65488a8507620b1c1814099950a015c3718a8c80d3015c54288690dc62a3202bc4fd005e2a2c12080cb0d461e7c35281a500d21754547849105da015c148887310d21cfc1748a8d02c208dc1e1820d102e03aa02bc10d1516050412080cb0d461e7c35281a500d22a3c02b8491150a046c02a815d0132043c056842500861f1436f86d70dea0efa02bc2ed0922175427e8a850ade1b84372838f0b2a023c02b8089045d01a60a0811109ea007400f801902622a2c12086a3005e1a940d2879f0e0e2a3c171816109da18d427485e30dbe02e440b84dd0a6e05b40348a8d086a146422c4161950a159c148872f09421e32088c13109fa04340178a8b04821a8c352879f0196050474788ad0b6209ac547816103f612440884161951606943838043102e13740b0886100d205b43e5865b11d20d8a0b0ca8b02c239fc6728c29150a177467c864d0112141c0d98d250cd20be441d88531b8e2a3c1108e4109060aa45468db106f617c43dd84691c06098c29082a50c160dfc65685470e1a19e4413833d094e1f5420a829b03960acc750867303e2181c42781f882232a140ae8187062e044421280ea84d72a2c12086a3005e1a940d28237151a21a433883c482632a2c12086a3005e1a940d28925026208dc5468671078904c6120892515161a8c01786a5034a2a141e28a8f04d604c4543426b95160904351802f0d4a0694492879f01962a14110826b06462a1a135ca8d0112099622f85f084832a2c3cf8572846f2a2c456848902c107760ee845884471a3431f414195160504017896d0919077600a80190785070e16a84c30d2904360868a8a82471bcc543410d8e0e18f205cca2d12c60ed2052c0b907b901e604984ee805f00bc5454069808621a405283b50eee070a017c79f150a02240ee810d115a16c42ea8079151a205c27e861d126e003c017818f03fe05343468227012e2a1c377852d04ca18c4351886510821b2c4978135140612541b182f3151e1d142aa806909ea034a017ca850f3e205c00785b1005e088c00682010245088e2d8802f057a00440918595021a01e45468937046e1e7c40b861d115a175400082eb10d21c1c4978631092a1b5c11182410cc1003e007889283bb00bc342820103fe0af41cb8a8e821b205c0178a910d0a07fc5428201150e1bbc2d88399021a17543cf852d102a032c28d8a8f150a08dc43a85a308461244111822100b61ca203cc26b150a00bc3c28533102e20540ee8a8f057a0c3c1c980790d3509ae3778a8684cf205c3e580ad110d0996545879f102e05042964165810e059211fc4950931036e06d82268477083c26d4237951608dc0a08027151d08de5458a870dde08d6545879f102e12fa0fbca8d08be0d3a007c00f0bc6010c549860107560ac20ecc1f70715034608d874a819f19e40a840998236033a007c59312462a2c35186a5046a076411d82370756003c300892301322a4422e80d08477180449183b701322a4422e862c846f248c54586a30d4a08d40d28a1f0b8a0eac41785d50b4107664918a8b0d461a9411a832908920c9c227862703b202643428a9083b3248c32a81d9152108d623e8a92844b2a3c2aa85288213256c08442238f3e010c26642198f4213320fec0150036007418b41d98b2602665438601150a076433686270fae07644928a8d13aa1804336862715161a8c35281a50df6270c2b3879f0086287c5118a8d0eee27c41f98a8f0ece122c0fe879f00861c8c3df8357013107f627d889705da0dba0ecca8b0d461a940d2864082c328b4021816083a32a4410c8582838728a45118237101906fe234857f151902e605c8302834f0594181419d88d2088c1ea41938efa032c0114185953a0b641c684b682fb0d1c4ea8435151904c61a389d502622a320bbc8b9152505be547849103390546672815082cb0f74019806f0d9105863cf869082b700c40ad87f082bf0124281415b8ede16620a8c82700da050a098c30d0059042637789cf106103e6209856881d3059416f408b8116054c26440d3951e0e041828186814f2a4c0218150814b04e40d24089851e04c2023c4fd0f3e205c07585c10112006c00b804712da258c54282cf012a13dc03f826a808f1e7c40b80eb008e02545424047808e1c1c2e08089102e006c00b8087012601fc05280d30326205c36e870713de1d740218151118a230c3cf84f90ae603a426e891f0782066c0be850b02de20fc4c180a681a7155434440a783860ffc3cb40a5902a029a03fc08100fe0892044c8170f3e2a142e080eb012a13f404380e90272) (q (ReplayFast.packedGroup 6 0x1541bc870705da1a4a00ec01d06c101762b2821b05da0c4402e4069995a07e201dce7f05520b7a019c96512de39fc74782a9052100be7028a9105921482004ca8f150a00243718a8c801321a454389d5193206d427e8ce5036607845428a91012a01a473f8e05094a1bcc32789bd1b8e00ec3a880091c8200cc60c81e305f2021c3d081fb018620142b880931516349467c81ef10a611b424f841d0f9e020c03685ad005e343c36285f30cf2081c01c87331b5d021e548826f00672a1c4ea8869078a015c5454009950e275443483c501822a1c27e80b515222a1422e89d510d21bcc4de803b0ea2170404a8a8b074202cc245805f001200cc3d0820103fe20bc3ff808903ea12c429780870149030602b8a8a80672a1454884fd012a01a41d086b9016611742e081b1034a059422785f70506096401980df01b21be201dca91007609bc060803b15222a1422e8a8709fa02cc43489d5091602d437989bd0ace170404a87a1040207fc417808903ea016c29780870531030601d8a870c9e2a4472080c110161e8413740c1983232640da8a8709fa33940d9880905f232b46e384a503c22a147028c29051207bc429811d083a1f3c0fc808380d20aa47478e7f010620a46d7837b005d00ee4348a8713aa0f1402b8a8a806713f45438a9115161bec542855d151a275404a85c108ba0f740b1815702a612ec25980650066039c14782830a02012435680a501ba00ec0a58a9c816b2a14548839f0ad902ce0648a848153050c1564069815201a411a8a8a80d32a1454880a9012a06fc5458069150e273c1e280cb0de626fc139885902621af43a4873b01d6051c20b40a995162a1c40b80bd0ffe2a445438a8b01522a1405a85b5012a1bec0268399016502f64e786a50d460bc44378314816b2a4454580cb09fa16d45428095150e1bec4e78139102e097c025804d05e21ffc41a82950e5604dc054815708ea0c840248743082d02ce27e816481532a142348a8d10d21a2c19140a5952216d404a83dd014a198a017ce0515223a3c154802e81272a1440587c6810f021c2c3809300fe19c418d867481073814548870102b219bc38c84a70105015e059805702e208d2041c1ed0521007600e8a86803f34943d9401d8df62a3c170801f003a21a45468373010608d427e81fb0b6200b429e85410152044424881cd0f0a0954082805b04ba07640d1826104b603040c240a9951a2a3c016834705c20dcc32e837c803f00744348a8d0106007c2e98491151d007e54788690a2200b200ec083045e2a44547801d003e08d405480b5015208bc548823503f602f445885d90b62093205ec23503f6087c42240b5816a2a3c54683731162228c2ec83cd0ba610442888446816b07dc547801d003e24a4235834e8153020c1178a91003a08d405a80a9045e2a440418a8f017a04343128a86821b1c1c07dc787137902f6547823505c207ec05e849501aa1104222810c817b0dbc05f89ef0c6902d6547801f046a22bc45888ab114606e42ec82e1079a1b9420883cf06c602f43e44083845e2a443e18083046a07ec547822f152203ec439801d0153159c3838835137a0d1c0b68245108a2a32041c235151e08bc5488083151e08bc54880a9045e2a444398a8f061a035424a830f06e608d438389ef0f5a20d435d872512de16c416687c3099e1cdc422826d016a091c1a28367031a219a054c23f1519020e0418a8f05c6175c439801f1162228c1e686e507d5020e3c28169048e2a34422844908a20c74054808281f7051407d423f846a07ec11f814501f508fe439823503f616c41c288450f5a11242278492828b14940a2422f870e08d400f8a8f047e02542da822f05962a320b4c5d702d21a02117c2350b6a0e1411783a1108908be0fd822e8347068c4ad8368870f08d400f8a8f047e02542da839901490da60a684c886c726f441a883c847f11742358469151a21a43d7823f12550d86383823509fa0cdc147873c8653256c4f7832913710cde0fd83688653124443a82030a290c9e5468a8f069a1944030847709f50a66547822107ae0a62192c0270dc603945464321824e0f6c321411d9852048408e423b951e0c3c11d42358e0e08d218fc6fb150d0c5e35084c0858f188c15482c682cb05941ec42cb803e0b2a0e8c0110026074215dc665151d00be2ce802f057500ce0198a84857f00bc15f426584ca2a1218ac42b0e2d0b7637782dc82fb273c0be431382e215d20fac1f51509022e0458a8481a3034454243058ab62a3a15ac2b508c906fe54281bf15250a7614e849686070eac017840e85ff174401786d285ef16cc547414382862a3a07ccce501f10bae17c866911110a463ea81cb8c160a4420a81cb073a00bc2564047808e2a4a174c02f062908d611a8a928087010c54942e5805e107a16fc02f0a7d0b3e0178636858f00bc36042b3805e1cb20d7c02f035d0ac6017856a855f00bc31542ad805e0ff214dc02f079109a60178268852300bc2a9428b805e187a142c02f09510826017820884f300bc1f842738f3e2a4a137c02f112109ae01786f084c700bc284424d805e0932072c0e51525087e017821e848300bc29d4239805e164a11bc02f0b8508be0178386844f00bc17f421d805e15e2106c02f10fd070601781c0836300bc2dd41a7805e08720d2c02f04e5) (ReplayFast.packedGroup 6 0x30a441d8c99008a19e401f8015085a028439a8e030062007c01d806908a900fe54689d510d22a2c6e38daf1852349427e8ce51932011433c83f7011a0be441d87bb0dda3a3c43c856705d6002404d8327089a10f42db8e7f00d20a943fc81cb0b120b5a00fca8d0216002200bc7071515000654580010df62a1a000ca8b151e017c54784910aca0bb41b3805100062a34547801f0002086c1f686ed150d00060018a8d00560024547849105da17542b285f9126e21a400081290d4a1ebc0338381007e2a1a000c01f0b621754032882f0002000c5468869001224dc0128a85151e0bb42b285f9150e275408380cb019a12742d885d500062a344348009126e00945478dc705da15942fc8a85019a005a028ca8f09220bb42b28364807f194401f402b80121a8c4578844804b002440084630f42019200fc00900062a34434818b003e1ef409e8876803f0094015818b151e371c17685d50aca17e454280cd150e005e27e8ce51852141c0d98a85151e1aa467c800900062a3424881db05da17542b285f9126e21a46d785b1055204d4376864905aa212c42088491d1e0cb418c85cb081639fc07185570bba0884278805307061fb432686ad1a4a109414f8297110a052417587b3036e040c158820b0105000e00184fd150a2a2c3d081ff151e0b14417805b006e02a411184910402091c3758a87017a1224107825880072a1c379837f015213f42d88051051605341168741151e01741bc82630e8e0bb400b887300060cbc195843707660852001cdc7002e13f46728c190b7e06cc04682f9195a025c547805d06f2055400182630e8e09bc0f082ed00122a14154801f00da2a2c00b8873001213f406580d51296253467285bf0366023417c8a8f1a4a20ec1e68cad02aa206c18b807d03ae166c64c407d951e371c00482630e8e005c4398545126e01d41bd826f1c0636c43dd87f11c320ae449c809700ba0de400185d505da390433c80a3104e388403e856709ae1f6c157407d86ce018403e871d072a0c6c0f880a480db017405480f2803f067c248805501a2104c2b481890d260d9c0658a8b03de214c73f84d7108a01b46d882b0802f2a3c02e837905da07346e384fd19ca16fc0d9808d05f202a42d8805105160534116818f012e13cc2788a8500ba005c00c8a8f06f2010400182630e8e09bc17680090ace158426b87931b620d2403a846b08ce11c416c80b304ea045404e8cf906761934400888510de217c00f82af095e0202028c05d151e0de4176831100a2124412a409789fa098c05480c1151e01741bc8a8500822a1c09185d506621e4c06b8347137a21cc1a4846b0f46098c3a3826f0b62025c06c8051051605341ae84c881831d04060821a81b30de4176849104a9035e27e8a87015217541988a8f00ba0de4542804104c61d1c2d8808102820306547805d00a20c441bc82ed09220952040c123150a273c2ff87db04ae25f4223834908d6070a02ec4fd0b6202a408882630182175454782ed071e01742448153045a0204273864712b6159c2ff8a8680bb16c4054811104c603040c3838f150e05f454782ed06120f94107805d0baa10940918331137a21cc12a82030dd1017627e82630e8e02a42ea8a8f05da16c4542838f030e083c18483e907ca109c543817d00ba035c02d828b029a1d0409183310d9e26fc4be897f0a45030627e819280bb098c54385d5151e03042b2805d02ce191a060c17d05da0c241f28123066226f4439825500c20302054c0a9150e0a3c08f40a9822202a4543828f023d02a65428a8b0e0e0a34141828f151e0dec1378e030096032c350849101b22a1469284fd19ca30642df81b31932078c33482f910762a2c3508121185207ac2ef84910d4a032c54385b103be1aa40ae80690c8a022405e85e90866371c73f87f10151036606c870500aa043c08b86030c0a07241bf82a081b32a1469284fd19ca30642df81b31932078c33482f910762a2c383828f00961a840908c2903d6177c35280cb04de380c54381e1151e0dec1548089017a10cc73f84891d1e19140d782b31c32020c03440c19046126a05ac34106850296747829a81271a8c35287070879021e19b8cf881071754131832d08020fe442d406d8106010408d8087151e0c34036408380120c3c547406d914602d4439826d01061c1c11a85b1151e371c451884500ea36c44a58c291292251424a805500f60de427e847b024221cc187826d06220c2c3d7882f127230640688d250696053406088a3108a36c46e38a8f04da21cc0688d25046a13f4672894b1852141c0d981211832177417c883b0f760c2c1a5814d062220bc18787070b6201d423d8093114621146d88dc7151e09b443980d11a4a08d427e894b1852048460c830b069605343d78939061e1c1c2d880751292251424a805500f60de423d806d1cfe132405289ef07d9024e41a87891cfe0b4470187f103d619e404940c18d260d9c73f84c9014a07140e387d8816b2a3c451884506f2010400c8017002a0d242358213078502ce07080da814b371c67285070366177417c883b0f7616c424181eb0cf211340528e410ace135c4dc878905a2380c41382df055a3a7c0d5898d10261dca052c2ed06cd024e2d8848313721e241688e03104e0ab41fd84030569021e06586ac8107228c3ab80d080db)))) (q (q (ReplayFast.packedGroup 6 0x13f4672850703660be42ee400d89fa2a1400485b10d42206c543852d0186005c1a8801f031e008c3a3800d151a1e3c0048a8d0a6608dc2fa85fb150a000c5478271088e12d43a280030f3a0d6a00fc5b10d42206c54380c3041a13f42d886a110362a1c0618a85002e0d4400482370bea17ec3c28747043600345468231003d008e350881b018616c4106401f950a2a3c02d8271075200da006c07d0d4221140064017801a01f400484fd0d42206c54380c3046e2a143c2800302a6053425e84c3002e1d1c0118845151a08c4223820f151d005e350881b150e030c2d8820c801b2a1c35082bf1521000e5438003151e0034162830f003e14cc00b84fd0b622a1428f8357105e022c3c2825d0d1a1cdc16686ff030d007e11b81ff06ae069a006ca8b151a0034548807d0b62002400f8385151e1cc4013401f951e33e401d8e19183216fc03e84fd19ca06cc0f48daf0012349414980a3001a2a4454689371c062a1473f8e41009e32b404684a50dde205c17c883b0c5200c400f82a5193200940068a91102e2a342be80a4804b30a40fc81210e02027471084a7013e27540248585004a16a416788ab037a053c032810706aa05cc1728dc707c20f42024c07d09fa3394720811303e203b40f3403b80fa002469284fd19ca30642df81b3014636bc546800d1c062a445428e7f1c82120c4518a8f1b8e013c33c8cad011a129405482f905d6104c0f2803100760a94043809d094e009408980b11b5e2a3400b807d09fa16c454281df0092026c02e87f900d102c62dc8c2902420082043c00d1c06005c54284fd104e054409f847b010d00960068a911cfe01f42c28731004902a654280a9033d028e0518a8d001a2a4454588190afa0292054c00d152216e454540a3950a30a409084fd1a4a30640f5400d950a0254051800d151d028e00b84fd03fe1d02006c0a315160024008800d0579029603e83710ee9028e545800908461e14542409f90d22a3200bc017150e0a3c08f409d867a19bc5484017802e2a3a04bca8715161bbc141828d051e09dc1a881d302a60dac3b0887a804333e413f8020810733943c180ce804b16a416740219b5e33943fc876f0575005e1378a8b150e2a4437780211156005a010c07d15162a440128a8d126e022404b84fd151600245488111004a12442d8802100fa2a1c5458731151900862aa85d5041a0bb429280210105025e183892e81272a2c54388ab115e0e4400bc04d002e0222012ca8b004a032c54386ef009900965428a8b0012024c01284f309fa16c414685330506049437c82110b8e0944045843509960b540ab80fd043a0c7c292851f04420ccc02686a50d46025c1f384ec812717ec2e78240804b13f454285b101162af4012846701260b34096809d01ee0534145409d950a13f42d8808b059a04b423384c906a20ccc35680410fbe12040ca4093950a2a2c0128467001214cc55e828d0e6e132c09580f7051500965428283051a085c54580090b6214cc543854b0ca61be454e86fb022201f45428a8b001214cc27e84cb086a08442d78a911c0634946728c99036a06cc0498c2903520be441d86690b62022c1108d0f025e0b540ab82a91cfe39042928c19066609ec0f582a71b62177c018801f054a009467c804d0b4a1a9435185ad0e020cf425382d3013a137c04bc19b10de09343a3809709c2073204ec07d1c823a3c174867f0e8a1b6204bc4ef09d60bcc17e85350335009654581570bae1f0c02686a50d46025c545800902ae2a1c14786df02d61da428289a90049025e27784eb03360bcc17e86ae81272a2c543828f10362a2c37d8316810713b429880818c220dba03eca8b04720022039c60f058d01b605880b7032d019e5468533005901964ea8727050d017619f8a8a80a716c45478399041a0e5c0ff820105790146230803d1522025423487a101e20a3c17a8a8680130024001805700de029a00dca8d06f613f43628ce51b62006c00a87f1089a380c33c8499058501260fd81fc807f38643228658807700c4290403399ca158c42780730b59007604f801c80571a8411a402586021d743ad84251005007e15c87910a41000e5438a8f00022a2c2d880030d42206406185d50171000e0008d2509fa33940b68c190b7e06cc542812118521774134883b0916000c22f80c906f60c3467c80091b8e0bac00f8db10f760094001800115161bec244802b0ace20e441a402b8002000c2448a8b0df600ac4378871124a041a015c9cf15161b9c370402583d619e422685b7004a371c6d88a85024230a427e8c191a4a07ac33c8c9908be0324068837b061a2a2c37d8ce50012159c2b28cad00d220e4252884f01f620d42f38589044209f40c38e7f0c260cf4132842d03da1f9c02680890066005a012c1dd011e046407b8284803f0004542800308be0324068830d15161bec2d889d50dda21e42b3801f10d22a140478771023203d4026827b0d5a02d432580930efd007e3708458802f1e6c0b8400380022a2c37d8a8d13aa21e43768009126e21a42d88a850baa058417f83030172113c229843f151e159c2b782ed02561ab402484ff05aa0ee42c7400180062a3454389d5002e13f4672800107ee002449b88691b5e175454782ed0b6239041548a8b1a4a124401588790dda02340128dc705d6159c74786e105f2) (ReplayFast.packedGroup 6 0x640038a8d03a207fc1a58050800b001403e88a300061a844a580108007349465680071b62004c27e8ce507ee30a403882f91076090c54684870c522a3c6e3837b0cf2113400b8013000e36c46e38679151a2a3c1bd807d09fa39045438c99094a04cc4278563013a129c1ef801518522a1c64c8007094a01f427e8133109e004c6d88dc70cf22a34547837b0ac600041878c19024233947208003150e001c5468469012a007c54740039c06044c545801d000a1bcc0018e8f12b6106c08488710019007642880730922007437980050006256c20d810910e2003200ec3930e8a1c442aa82ed044a0214040827d037633e4125801c802b2a2c0038a8d152202540e8801500310036001800d05b9007e2da8007151a001416283991516005415583f50189005e2db802e8027005c009401b898e2a1200bc0170d422a2a00cca91012a0e6400c4017802e00144518a91150e0afc5454019800e2a340028a91035a16d41fa824c802f001403e894b0023097c493400180fa0002003ca8b000e2a440088a870972005c54281d10029005e003826f1521005637780110f4220bc40b84dd051e123a003c01100122a3c1878007002e00542aa8175003500560028a8f00121554543800313ba006400a85f50bf6001c27e84b90dde005c24a85b500220c3c542801f00b600dc014803d05f60d6408f822b03a60a0c282837703321d8a00fc011000e002454783a50c41006603e8007150e12e40018005002e228c0088009108a21a435286a3003e2a3c1d2855509fa16d418782f308860df402d8339105e082400c869a803f167c18a401980ee08a200bc07d000a228c1c440158006201c031400780062a1c4ee86ef00fa001425189371146211412788690d4a1a8c4a489450c660ef44f487670d3e018c119876302fe001c54f4011951a01f400c8011108a2a1c00882bf152100465468011002e01f45468011151e001400a801b049d005654780110036005454280190339005627e8a8f0012155454280950b6a032c13787a101120e642ea82ed002a0d4a00bc0171521006e004800504de23c447788750431006654388170032000c00288b7003614e43d0861d0629006e542807d000a228c54880950b6a1d1c546801b0d4a21ac3d783f50175006e2f18005116e2a1c00888170032000c33582dd11ca03a2009cd25193230a40d48a87094a13f4672888303ad004613c8a8d000a2a445478a870006277449b884b085e228c00c8a8500121e1424880ab0aaa0bb400882bd031e03fc30c400786da204c00386bd0d6a0242008c1fb0006004400983b1038219dc1774019950e1bbc006401780fa0014547800910ea000c12788f111de23ac266879b0c5d00160028a8a802b01fc03c400d824e04ec3518106800b002400b8a8f0012000c002800d150e18ec00a401780a62a4200ac13906b500362ea85a2800b2a1c0028019002a2a3c0048875102e124400186ef009e003454689dd044a0bb42aa887301a611ca006ca8f00aa0054542823b00f6159c39c4005803e2a3c248800d09fa2a143c285b10012000c00287a103fe022400b81190142008c408882f07a6086c2f182e70986186c133401780122a3c002824903fe21d440b8491150a1e14001818700ce0b84012884b126e05bc02d83b9150e065c3f285670e0e273408f83810eba1c6c2814005951e01f40048875092200342d88003046e005c4258937000a005c322801f19f22a3c2488dc7001a30a4283807d09fa33940d981e9150a1e140048d250b6238640018e410d8a023c08c80a10fda2a1c64c883b0dde013c02281ef10a601a43e7830505ee00fc25383df0046009c542800d151e124408c80a1004601f427e8c99003e205c0048a8718321b146728cf91a4a30a409084a5009e32b40e78dc707a238643778191046e17d42fd82a90b623904030834d0d0e21ec2b18e2103e20adc145814d0d1a0f1c00d81a11b5e0d7c0048a870dde0644547887509220034542800309fa0b14111828f0506013404980890122032c35280e3060e15dc2e485670e8a0bb41ba401b803e01f40048a8718322a3c0278cad0dde129464c84fd046e17ec67c8dc7001a30a454281211a4a16c470c800319ca390414780970126022404881f301c60c1c2d385c90035009e1f180cb0096013419a868d09860f4a002c18705c2009c0c7814d005a018402f8a87000a24dc40b8a8f00121bbc1a682810ebe04042b3817b0eca03bc1898865125e06040188a8f070205e4202889f05462542018c81f026900b60368197017e1344287851306c9009e54782e109222a143c2800309560094063805b07722a1c3f281970a3a27741c0815f0a1900961e982c10305008e06383ee80373a3c16340178c8a007c40b8cf9151e12446e3800d18522a14090807d0012349400182a91c3213f46728e41151a36c403a85330a92005c162837b061e00b441d827d030e1eec2f58a87193212940278045035232b460c82230cf2006c0f9804d011200cc01f86a30f36388425383df03e20adc2d382c71d1e145c194401f951e1244006800909fa16c454281fb03be09ac113829d0bea007c00482050daa000a00fca8d0a660c3c016801f030e1acc035842108520a0c1f3854c803f2a34187853309fa16c40ef81fb000600540ae804106f202bc2f780b2802f)) (q (ReplayFast.packedGroup 3 0x2a1c0048023151d001e5428009000a2a1c003800100222a3c027805f09222a4404a82ed032e004c01a88170e0e06da009ca85151e013c548801f0922001411e81d5112a053440b80390a5a032c0ed4011803a00140138012800f001400e80170022001c5438029004e1a9416e4001800200aa014c0010469009e0008056804b0004072402380020c9200fc001008d007600080428033000416d40178002135200ac001014d004e000879880230004056400d800205da003c001013100160008252800701bc000c005150e000c0008a8f009e2a2a002ca85000600040038a8d00b2118400c4003950a2a2c00280030d42) (q (ReplayFast.packedGroup 2 0x32b40008c29113a002c3718daf0f022a1c252801b08f21734008852b01f218a460c812119f20e6c7028ce51136371c3dd815b005e2a3c54880131a4a020c04e80051c82129c1ef8e8f001a103401088510011003e0138014801311bc00c4005950a205c002800f0011004e54286e3150e00945464011950a) (ReplayFast.packedGroup 0 0x151600040018027002900060078a85000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000080800010000000000000a4008000000420100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000080800010000000000000a4008000000420100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000080800010000000000000a4008000000420100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 58, 87, 98, 101, 103, 156, 175, 183, 206, 219, 235, 250] 0x4000800080040000080800010000000000000a4008000000420100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)

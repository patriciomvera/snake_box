import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcd593242)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb5563234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181c7)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11e88c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13583a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb956b236)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43a869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcf597242)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc53837) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11b806)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xce595242)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc53897) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb6565234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd55a3246)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649276))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b448831) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c336)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122894)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4b837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc33857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb8569236)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb4561234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcdd94242)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2e45b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0x2022043e879) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5d64234)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f899) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd4da2342)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd1d9c244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb9d6c236)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x122814)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb7d68236)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13a2644a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f55e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a804)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021c437869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e478881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6d66234)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605408))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x102169) (leaf 0xd55a3344)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a452825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd259d338)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69853)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcad8e240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233464851)) (.fork (leaf 0x102a03) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744d895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd0d9a244)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2744a815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xda19422825) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4d62234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x121892)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d459895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28545168352871329dc43b88790e221c6450c8a1515120e163aa83658ea60d0a1adc86b167221ba1acca1f14460b821a9ca0f168e282a1a4c96512ce064a1a1c87b10ea065a19fca79036a077219ec4db10f62142193c36b08ad0c9649c894115110bd646e82f4864329f451888011356263a17ec2b7118a0bd646f819685db09840c642dd8c56259c30242db8d5e2c7c35442d9823e04840ca42b794f623040bc88c4856b0adc15a818c85af3cfc7a74211842235fa16ac2111af90b4e1088d7a85a308446bc42cd842235da0e1c1c3191d0b2e0e18c8c8593070c64542c783863222162c1c3190d07160e28c80857f071463f42b3838a31f2157c1c518f50a8e0e28c788393072462f429983923172148c1c918b50a260e48c588503072462b427d8016313a13dc1ef17f109e60f78bf684e307bc5fa426983de2fca12fc1d517d509660548bd283b7076c5e1425583b62f020f4c1e9176907de0f48bb2839f2e940fb81cf172d094e0fb8b9284a3244c5a08916849f287c296871a849b29f451c880b1319092e5398097047b0d74088423584ba0fda119c8ab127e2442116c6af15fe1ab2114c58114aa1e22113c2bd0319089631286ac84471acc309867c8443179c2f48a88843f066c29288a10a31087608a8a72843736444068d92842335cc0008d7483e3318430e8c6283d71d043a187450e8e065c4488893151100a653981110052045a0ecc07d00f1075e5e58bcd03a314bc53b41c998a6067462a41c598ea18c463b41c39906068464240cd8aea033453c4101987e30f455c8c1281ef309c07b8c288017002c61c8c27185206f400581d503de30e40808be917f2302c00581ef015230e40808c3b183e30846098c0717ee08445f241bd97fa2adc5ff41019852309c5ed8aab17b9002e10d810103de2fec0ea8bed03d62f640ed8bc9038a070c0e481d103ae06f40058f4d1e962d62005c00b16cd06f60de8b7483af075c5bf41d183a22e320e4c1c91739070e0e18bac838b07645dd410183de075405481db03d2303c6088bfd17fe2fe45f48beb17b62f745ea8bc3176a04040e781c5172a2e5c5c88b8501722e0a080cba5173e2e8408081f0843707bc0ea80a918463094609820518162fe45f5821197a62f2c5528bcc840b304c5fe8ab317fd07de0fb8b8103322e0a0fbc1c5170907c62e08a7283df2fbc0cf8bf083ab02a40f58bd6815307bc0f881d5039e07145d38ba917422e545cb8b91170a02a45c141f183d22eda0f7c1db178907ae0f581e903b22ee20f5c1db178d07a65d780031761076e5de819b177d07660e181d51755070e0e481c3173507260e881c9171507460eb81d116f9075e0eb81d91e963d245ab41d980162d920ebc1bd16e507560e181cf1731070e0e481c3171107260e881c916f507460e881d51e923d1c5aa41d580162d8a0e8c1bd16e1073e0e181c5170d070e0e481c316f107260e481cf1e8e3d145a941cf80162d820e4c1bd16dd07160e18b77038a07247a18f41169d07260058b5c838b06f45b541c3838607147a28f4316a107160058b5e83872db40deca6f16d1002e5358b5a80130024579800a83530024578800a834f0024577800a834b0024576800a83470024572800a800f0024567800a800b001454c80068343001454b8006833f001454a8006800700145498006800300045488002833b00045478002833700045468002833300045458002832f29c45368a84832b29bc5358a82832729b45388a80831b29ac5378a7e831729740054189948a002a0c2c9550015060e41280068303208c003417d9042001a0bdc81f000d05e640e800682ef206c00341759032001a0b9c817000d05c640a800682df204c003416d8fba000a0b5c7d9000505a63eb800282cf1f5400141658fa6000a0b1c7cd0015053e3228006829b190c003414b8c82001a0a4c63f000d051631e8006828318ec003413f8c72001a09ec637000d04ee31a8006826318cc003412f8c06000a087c5ff000504362fe80028217157400341058ab6001a081c559000d03fe2ab800681fb155400340fb8aa6001a07cc551000d03ce2a7800681e3153400340ed8a96001a075c51300050396287800281c7143400140df8a12001a06dc507000d0366281800681af140400340d589fe001a069c4fd000d02f626380028173130c00140a98982000a053c007097e0012052c007097a0012051c00709760012050c0070972001204fc007096e001204ec007096a001204dc00309660002048c00309620002044c003095e0002043c003095a0002042c00309560002041c0030952000203fc495001101ee243800880ef10f4004407588760022039c255000901c6127800480df08a4000406b84460002034c21b0011019e0b4800480cb05040004063827e0002030c13d0001017e054800480bb029c002405981460012026c0a10009012604f8004808f026c002404580ee0002021c075000101060398000807f01c4000403b80de000201ac06b000900be0338004805b0194002402b80c60012014c05f0009009e0158000804b00a40004023804e0002010c0250001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20ac206884f021a21d453d845f08c2121c3178a7d06d60aa423984570dee29dc39c89e70e29104e53984430f3a29da207ca7d0c5e113212fc0990a8a29ca0dfce071c3505e653c8aa7037e29cc22281de82d339ec0d18e7c803b11446998023004200940198039005600dc53a807f07ae29cc5538d07005a331464e8c91187a09f40e48c1317fa075c12c825f04f6302c60f8b9f039e07a40ed8bd117ce09e46038c1b186e312c14c8c73038a070c64d8caf1722094c5d181f704aa2f3c5f182711806305c6198c47052231c415f82cb193232ac6618cd70332000c2818cb3197e334c6778c29185a310c1448c6d05660b2464b8ca71976333c6758d051a2e02645ee8bdf04d2300460a8c2b18820a0463482af058e32546518cb71996339c6808d131a5e350c53c81fd1aca082c79b820d1ab224ac25a8e6d1b7600bc6f18dad003a367c0068d490b5a16ac21b8d551ac635c4108882b081a213c24d810d082621d477c8a7b1c16117c25e823b1a3a121c6c08d290c5e18a4311850d1b1e34fc53e8eaf032605e40cb8d5302d205940b58e350bd635846fd8d931ade367416a8dab1b1a36e46cd8dcb1b5236dc6e38de11bea381c70d8e8b06d212ec7778369098221dc73e8e991e02397c792848f1daa0fb41f7842107fe373c2198f2f1bb624fc4a289091be2387c7248e051c5e385c7228e2b1cb239047358e551cf239a47438e771d2e3a147548e951d7e3a947688ebb1dbe3b347758edb1dea3ba477f8ef31e0e3bf47888f031e1e3c6c207845b071e29da173cf1705cd140e4958a7914ea140c221879d14ed11460198039086229d2086c43708a20f9c0c98629021a1cf2281ca73040e045227cc56710562464242cb470909132e53c857314aa1e0a264c57314aa20ac48a407f8992254403f44b389663c8a173c4b31e4104261738a7a80ff132c26481090a8a29d40198039004a000c0cc801109f214144de89c5138e0fbc1f883c106ee29f44eb807f0f5e10f453b85210a4e14bc0c985030ff612c2281c1970c4a201427f85df0a6101fe53a8505004a271c1f883c114fa275c03f83ef06ee27144de80330992151408484cb09f200e428185390c4a159c2d785dd0bbe14544ca85170a3d14e601984c90a8a0424265850314ea141401289c707e20f0453e89d700fe0fbc1bb89c5137a13e401c80030332159c2d780fb0bba177c0cb85150a2e2a244d58997132a1fec31581930a4229da298c5670b5d14be324862b0749147e4d68a888a2f293c52f4515946a28b4544451394ea1a24348867e8a0b132c26480370072000c0cc85048a1f264c53e450594ea143c2a281090a09144653a850f887a29dc30984368a1b29d434486910cf1142629084388a0f05bc0b8884a8a0b13e453a84b5087a29dc21b85210a4e18340cb87e3032513e62c8859d09f22bec2e941b9837229dc3a1873c8a07163c2cd85d08a030da41f644a389fe29f454484a3135a265227fca7d09f626344d68a351511050653a8679028219da0a4c14914e913ee27d8a7c89fb29f43ff817b09f7263c5a689928297052c0a2867489f316442ce85d0895312a453a44f792a213cc24b4149829a052433a44cb899200cc01c8a751256110c3ce8a7689932aa453944c78ae620ac2d7884f01f60d0a24fca41093d0b9e1728ad305cd131653a86b30c0e19fa261c6b50d722a22220c1a50881130676183d51d8911061fd83cd082a110225fca750d161a4c33c44bd9e16119c78644bb93b60fb225cc87115fe21ba25bc85910ba213a25ac84d167a212a259cf1d034e3c7a258c82f11661f8c3f044af8d4e195c35244ad8c5e2632255c7bf0941125e24b8a72895304c409d8674894f24ac24244a58692281a251ca2d130a116c54489bd0d9a2782250ca3b093f18bc399449d8f022cc43c3449b90f226f442744978b962c342e64495946e2a22248c6f50de6064a247cee3138e3b92246c56d0b59122e4158408891318a40c9444b94f206bc0ee43d79256112c3c983d6890f1cf45978734890b159c4a3891488ef1e7453b4469938e0dc41f7445f820605140cb445d8d4a2c8c35344518b5610dc08181450686114222dc87710f22a22228c1970fe2212a226ca7d1476274c39986f50de60d240c988051319112e53c81e1043a11163d384438b5a2c342d5443f901a29f221ec79d14ed10ee0828196887329d421b860d0c26064c0cb882f0fc6213221bca750cee2c8c33a4179820a0d0c0cb8179109510d64018866875f0eb456983ae8783271c1e08aeb07dd10ce4348b3d10cd10c63c983d68783271c1e0442d94ea19d4427814b0685106e0f08a7885fb0bf453d44138c1e064c41487eb1099104653e8349049907760ee8a78881f069c5178f1d1e2a3c8c78b8f2b1e423cd47948f3d1e663cec16b440d916a1bd42b6851888170f1c56b83c8881322ac49f891a880f198c336822c88071fa442943fd9166064a1f5c1a70919079e0f38a7887d30ddc12643e790520f963f4884c87af24ac2b985ac87830da41f943bf832e0d0c3fe886e877b0ea41d8806707a20652176c26505d90ee650f8a7a876729d426d86b70cfd0e9e51e8732874b0674373860d0c090e8e50f8a08873718b40c94385870a1f421ccc313061e065216ec64905b90e3e5248a19138a29621c6c009149e273c51a8a5e8717) (ReplayFast.packedGroup 6 0x12f45108a7a805b0d0c0cb87e310a500963178a7c804723944718196804326944d58a88803b152424380ed01e216aa00dc025005a006c1b484ba80370084012801b005a008c53a802b003a046427987bf00661acc31186a70846123a019c023004200ac00e801b0232009401684f3006e29d41e087bf006624ac01c84fb05ba163c4a3882b0a1210f216ec03314ea008c0108025007200dc00d802b003a046401683c109f624ac0cc800d05ba140425a84f30f7e108c21084af0c52064c4148165128e219a21ec343109d0b7629e840c805b29f44e9819914fa00b401180210056007400d81190a9e0d243178a3b0f7e29d4001800f131a26540ba840f100a14dc0c98491032e181c16e41799292127204ccccb19c100b6019803900460084015801d003604640128037125629d421e84430006066427984a30782026453c817904021f2401686b309521a9c4ed848e8947008c010802b003a006c08c84f3006600e40128037125629d421e84430006066453e89d3098e26f44e289c707de0fc41bb85470d66189428f8a7d0c4a1acc4e9811909e624ac21e844309ee145c20c85dd0bbe128c27f87c7129e201435884970c92153228fc6ab0d4e19243d7851f14ee16bc29085df0326201427f454794ea00dc0cc8023004a000c019803900360084015801d0232131c4e383ef06ee27144de843d14fa274c019803900460084015801d0036046401b892b000620ac2a3851f0b5d153607181928a8f29f42ec8515032e0d0c3ff885302f6265a28fc023004200ac00e801b0ace0462263ca7d13a613cc4958a75087a110c04c8a7902f208043e484c709f5145e21e85670b5d14562ee85df0a29141e29b87388a0b29dc2968a7a89f724ac01644f7841e047208cc11914e5132653c864b0f0d12de1be844188420fb210cc8c914f508564eb848e83fb202c4e9843283bf0df421183ec805b20ac2b3884f0b5e17641a1401b803a29d401b802b005e00b401c801b004a00840118199042a14140ef81fd0782141c1e087bf12a213cc27c835106aa13dc495853d096a064c0b2843306d212ea0feca7d0f7e254427984f90a8e274c1a8854d0921077e3118a750d6629cc10c811b06aa0d7c1a783610f8624ac415822d0992192453c81fd096e0f0425a854b032622cc1f387eb0fda077c495882b14ea0f044278877096a126c45983e70fd61fb448d8a7b14920da4220849507de1e6c1ff8437150e185c1e784630755077e48d8a7b03be29241b4844109760fbc1ff8a87034e0f3c231851707561d2c30b8646896f29d4359862314fa28ec4e986a7096e271c1f78377132a26340a788050a3d12de53e8a3b03be12dc27d454f8f7e14f437a84a08a9b2014219454b8ada22d448c451f89221cea283ca750d661924303867a83bf29d40a4814f0f261e9c39d8a790dee077a282ca75006e00e400180250a3e1efc4a884f309f20d5427b8537032e14141e085068a3f085400e8a75005600e40198003004a0084011819914e6046c3e1854b138e0f041f783f114fa275c53e862f14760ddc4ca898d02ea147c0cb454b842a00ac0118021006600e400e8a7302361f0c01b8a7506ba0d84495882b109e0d0c2a580f101da16ac3ce8a768a9706640118033007200dc53a851f12560094006851b0a961e7453b454b896a1524243850d0c52064c0b28369097610ca24aca2f0929146e28d840c8a93040c07e85aa899324ac264451f925629f4207862f147603cc07880ed0e7616ac21886f70f4e14460ef8a7889970f7c543421994e6144408d821914f21e4c37884ca8a2f20ac28b851e8a8f29f451d86270e661cec29e814f0a8b29f451d83490a73264459c89948a3f116c427451194e6081c08d414b94ea12a40a5873a893b1f1c28b448f87da2b9c1f8445188421402149cef7034a3be210ac02314ea10f400e8037005600e401280210332114453a8003042a13cc4a8848f138e0f041f88a7d13b60a4c21987ff100a12742938a76893b065c24e852114ed12760c986490989123e288895109f213cc28f81970a0e141210aca7514e6123c08d821514f2192c2b9849c88a329d421e8023004200ac00e845114f2123c01980391256110a283c50113b6141a27cc92b09f1147e2938a768a0f0d444958507086514164a884f314fa274c282450981da03ec2eb4505832e0d0c3ff882b10e5140e56481de898f1acc25486a6891f29cc101811a88a329d40198039086111364158918888b38cc18a8e3482833b0c76289b11366065a086ca73041e046a083c11b14e501fe0cb87f11191007600e802b0046008401c825f00fe29d401b8003004a06640838a7700460084015807f022a13cc012803714ea06640018039003a04341e08a7d138e0fc44ed83ef06ee0044290852f032620a445988050fc2251c0a04107820e0f04209840e820f29d423b810714ed104e3df87c304390f5e5178a3708b505e653c8a7503c21e9c0838a76828320ec439411594e62a9c08a410d94ea10f453b81079256149c2844099925629d43c9864b0282131a00ec023004200940198039005629d403f83d7125611440bc87c304be066400e83c1081d0076019803914ea24ac2098a75003a1e7453b401d804600840198039005600dc53a807f07ae041c00e8437125616ac04c845102f21f0c0018199001a))) (q (ReplayFast.packedGroup 6 0x17246d242af8b8e36ca108c211055e17f46b142af8ba235c2144c2d5051217f46b042898ba235ba134c2d304d217f46af42698ba235b212ac2d104aa17f46ae42558ba235aa129c253059202d463582b284a7324464b41f783ee0b1c157828918cd07de6488c9483af09a42cf81d704aa07dc12985d48d5b3bb42128eee86c325441b08a728d4b0d0c0cb885302de21b21c2c0070709158653e87ff0ac11a7e0008833100a1f822c9c6b30b25164650e8a23143e16441d8469d94fa11cc2dc45978002165a2caca750d6e16521d3ca1d074d1a6e0cd809500f105e60cd807d055601e2004c00902f112c600084b087d30da41f4440d833610320dcc1af0371088e1118a7484cf098c13382328d1728744b08a088d130c1456b83068d070c2455483028cff244c58a891a8cfb29dc38c8b050e2d19ee3e3800913b2253c52f4115822a0462297c9670a5d02ae0cf80aa87870f0c53e46798e2a29da33bc71314ed19d638c8a768ce7001c3e846718cfe29d2170c2e114f519be00087e0834b06944f0466d931e29f2335c99714f919a64c88a7c834f069c5234667931a29f2332c99514f9124e0d484928cc31dfc53c455f833e157a32ec8c714f5196e4618a7a871b25141c6422b800208aa285c8c514f50d9e001850a828706740a142df85be29ea171c2e314f50b961728a7a85d30ba453d41a383460d9a323c1a10c8d095e0cd8078806306640184005800a095a1e5c3cb14f90f261e48a7c878f0f1c53e406d800601b2302c19d0c09196633d8a748caf19f453a46518cee29d231ac78514f1174e3888a768227044c5394111822229ca0f1c1e314f107960f28a7883c3078453c4519833614622e5c5cb14e5173e2e98a728b9b173453944e18b9e29ca24cc78114f10a46004849884e329d435c89bd0cf507a62708a74816b0a4405a8c47020230f461f8c490bc229cc6148c2d182e07a45fe80cd17fd06f65fe858517fd02d631a82711852309c0de8271184e18d405a81e918323004134859f03ae09540fb85d504a62e3c54e8b90837b304c60b81bd03d102d65fe80b517fd008e71980231c69193e53c877f164a1e0a322ca770a5a287c30e87108c87249c2b982508c8309ac137818c818b0324062818c8c7f331435d8cc68c7b251c415886e8c770dd40c646398012126208bc11714e513360cc882d09e21332112c6b3044917562ea8ba284e309c4618403380663c4231bc0331e1d18d61388c3283af075c5e7459f8b3e2f7a319ca770a5618b653b87450e2918ae3fa88c88537378c14d8de48c43346c3a48d1c8c2f29dc3a186130e31182e53b8a89078a1d1c38a46099c66238471a4603925600e448988310325180641b826d122517fe00281948bfb35641068d568bf734a468d8acb1a3917e66f1887d1bc9179e3db877c884b27542128a7c8b73091c1e54591847229ea24ac3430b22065a1e2ca19142a2a221d3ca1f144629ec11c83a8864712545448a1514190c461fa8ad907d90c362a183a684fb1354426420d8f7629e410687c514e509e60db81b5031909662a185ca840b0c8c4708a7a83df0dc420083a883ab0f1453e41c983321332037ca770e322c6c38a406580ca01bc0c641c58c4e1d0c39b41c3914222740c9411b94e60874554811a81ef0c441868a8681eb378c1508de4815324545a189108017179c2fc81c3038a076c63981c904f2096400580a903aa07bc6278c3d18a22ff410280f517fe30fc2c58bcc81eb2f4c5f580f717fe2ff461f8c3d17b62f7407a85b914e503de5fc8be517ee303460f80f71869096612c8c0704fa040460d427984fa040413c8c1f186e002c62845f99922326a2f3ccaf19390a666488c9883b70a642f38271186e076c13c8c208bcf31341388c31184e30a46258c3f157630f2138c1db183a306c10281e9839e300a0edc1cf04b230220e7c2710bce17e40ed81e90baa073a2fcc1d717a1179e2cf8be08bab2e7c27a8ba08ba335940038d668b93367c0028da08b8f36b441b8dae8b87170c5398e6f06c239b22e1ce6d12a239ba2e0cee3080a3b922d4cf2f03523cc213dcf3700123ce213cc259181a09ec2cf81d517d1096613c85a903ae09622d4c59f17c9086e6c9821b14fa09246c845a794ee28742d2c61b0e21168624883fd140d167e5ed825f17b9167661e8c3f0bea17bc0cb459b833e06522ccc92b09ba20bc4264597848609ac115459589ae19fa2c9c6250d5516463f888548b1f213c42a84db02de065a2bec7450e860d0a2bcc87f027515d653b861b14ee28743d087168adf149c38d456b8e2e29da2b1c61b0e2d15864d8899687b33b0c1ec8ec4827722140cb41058ac2158c0c940df8d5204ec06f819681f329cc07c81050b9915962ad875508b515763878a7682771a9409d86a88ab71d643ae83428ab31efc31486a48aaf38cc71a844511e629ea113c2b9044d08d621082348aab19e453a45538bb6065a2a8c3d107a606522a6c0b7017606322a3c88f112a065a28fca7b0fea249444f8a1b0a11145e53985cf01e2172a284c8c114f51406230837108ad13ee76189a31d8913de47788f5032d131e1fa8adb07dd12f649d8945151112be120831b060112a61bb83ee894717dc2fc8a88893b1b4c3688a8887fb22d41fe42dd905e064a01cc8b3105e244a01bc56d116a244a019cf0b1e1a) (q (ReplayFast.packedGroup 6 0x215e306819290a32bfc1df484b94ee1d0c40e48499b0208ec6c148479b021fdc6c1480d879e2032422c1f303da2a1a303c6070c09210e275862f13a61adc353484186c20d541ad84e914e5205e3a08816907f1fc442a817d043120e60cb84950fe220b657c8852904f0d841aa886b104b13cc539482381f2142a3c8c7430f21208630d8a74903f29d40fa856314ed207653b81f50ad6184c53a481b8c0a064a40cc81914e510be21782908ffb1ff446c4819840e044240bc747151120567158e40902729e410381dc8897080c22548118686065c407c7fd10e1035e32880d70cad08161028194901b0f3454341b9835e1f2c58581b8900f1d140cb47ef8e8a157a20ec41d14f91fb61018a728fcf192432681928fc333ec68747df90f613ac25d886a8fbb213c59988508fb7108c1f647d989e607f23ebc7450e711f5629588ca8fa7184c2e9441d879a10741e447d18e8a14ec39c47cf89b2213c3af80db160216ca3e6c5210a31133e26781c88f97188c3a1873a8f93053c09f873a8f8f29d430987430cf91f163fa87c3909a036442a407f94f60bf417a852b00fd1ef626c85db0b651eee17a81970fe219723dcca7b0fea28a4284453f8a7e14623dac93309ba1eae296879d0b591ea653c81ed03f607823d3c42b07d907e653c81ed03f2078a0dcc62303711e4e3c987848ec3080c08844679456119c53d475f81b603642d7475b8ba603f42b547578bb2149c2d844c98f1a13220d9c42507e104ee09d875b0ebe06ca09dc7570ebe1d843ad813b151106ce4438196836306cc0d8875c8f2b1cec39c86230a6e0d0a3c8c6270e751e2e1e182ff0c62097c24347878f1a1e1632587888f0710941f8478194f608dc18782e88eff109421088668cab14dc2ec85d68ca7195432981928efb097c04b85ca8ef71f9c3fc866e81670d5405983308ef3273435c86a88a7314e453e40df90ce21ac0b880de8ed313540e440c5818a1da23bbc19706861ffc438477594f614ac33c810b0a151dce20083ee8ee314dc3a2873d16421ce231dc99f1342065a117c3730c7508ae117822a8edf0914115476d846208aa0adc15b02851dae065876986aa0cc23b3c46108ad1d9620084a88ec700f4018475d84e609d40c6475592c2258c0c947538dba29da3a8c961100619ba3a7ce411c8611147138e091c251b4e53d89250a1111b653c864b0f1a18d211ac40106d208d21c7ca7d079e11b41e541a9925206a43cf838e8da3100412e83f28d9b29f4240815f07851b2e74e8eb88d933a7475942d19d1e398c16846c79c723932362ce0f1c511b0e7078e228d8337a46ff46bb9b7e374a2e8cdbf1bb1171e2e885c68d63348469b46af8a36342a2feccf71a15172667b8d10856b0ad467045c1994632f2166cca3196d0abe15786d31c9d0abe15786d11c750abe15786cd1c490abe15786cb1c210abe12a86c91c01095610d85fd1bd5086e10d85c91ba9086e10d8255055e0b346c4421b8436370212ac5c104aa1b1c6a745c18b821b1469c45c18b521b0c69145a98a361b04686451b8a361aec67c451b856a1ac467142c580022014438883b0fc10ad614086af19990a0614082c5197107660cd8013056a0762140c2930502329203cc19b016e01f40d680788597066c29a851a85471e7c0d48931138a289c52c41cf839e0b2a0fbc1cf185a07dc2e08c448527073c15185a9185d00ce14980328bab175401946e385261b8a3a6c5d50dc51d2e7608ed28e633afc76947259d823b42390cebf1da11c7674b8eaa8e333a5c75447179cb20b5238ace2f1c8d1c4e7188e448e2338bc722470f9c0e3872385cddf1be91c166f08df48e0337846fb46ff8592372a108cd4304211bee6a282108df3346469646f79a2e34b2377cd191a5d1bb66768d028017002c66c42cb985a0a8a0e7c2cb039e3012165cc01183109ee793827a857f3c9413d42999e4e3caa129cf251e5502d605a8cc0801702d40058cc283b7094c65340b58dda0a6416582bf016a076c63846ed84a632b2374c253195109ee794827a89673c6425940339e1200ca371cf07006518de78286368dc33c0c31b42939dc20a4a2eacedf0525170e76d85d48b3f3b5c2cf42d59cd60b52169ce6905a505a673381690b8639d20b4c1691d051b4e71b86d19c421b3670686cb9bfa1b266f385fd9ba2172610d8dbc8593363c16442c79b1a0b1a159cd8b0565171e6c382ae84370b342e385c91b0a086c6ca45c98b92368a2e3c5c71b6108466aa82108513354c14442699aa209a22e8cd4d04a90b3636382cd0ba2352c2fe8d5a8ba317446b446c79a6a1b1668f86c39a121b0667a86bb99be1ac666486af996a0b161408ca08547310c0fb42818b821abc16282a318ca310414046af9922324a2e0cc2b0b53300460a41d79722075a16bcb8f03ad09ee16b827b0b523cd213dc27b1e790b5e16b85c10b523cca2e0c27b1e750a4e1498ef50b823baa149c2931dfd17562ea8ef30b823ba22eac2931df9167e2cf8ef10b823b9a2cfc2931df50b5616a85c31cf10b560b48e8685a70b4c2e18e7685a705a474242d185a2170c73942d182d23a02164c2c905a2086c6ce42d18b9236aa164c5c71b710b1e16382c90436366a164c5c91b510b1e2e38db685670acc163821b1b310b1e2e48da68567171c6da42af855e0acc10d8d968567) (ReplayFast.packedGroup 6 0x1aaa303c61f0c0d1e860d7847486f7287c36e89a086f30de41bd818c8abb29dc2ae85d283eb29dc3d0861b0aba07d212bc0cf04ad292e06180c70319291e16b8718948b13ec53e410794e6045c5508106947f38f4519c9731ca205a2096c12d0bc229ca518c5b115ea16ca465c6b7119528b61b08116829b05340cb4a2b987e30f4096895514e5289e24c8b2d0cc12896260814114f9288e6f18add1bc91b1e36382d085bb20c416e4a21928e285e279886a901f24fc40745cb94e6251c2e54a0f928e249c48e4a038e722c7439b446788ce29da4ffca730406045a4f1c56d0a421b6c4f1455d964e15724fdc9fd140a19fa4fccd070c4227c66878d248ca329d426e8650931b29f421183c715ae0f222bbc94714e510262bb898c846708cc58884089223246c588891091ef287c47b49ed91ee29ea4f2ca770e86141a454c8a9115a064a4f1c8ad0a8214624ebc00d04ca00f44eb48cf87fe233a2fdcd2b0bf6341c68749e1855211e428049df83ca2ac40ee424384860a9c3b649dd8f3a272239ac89f0e691dbe1bf876e93af06342a6803093ab13c40e4c64d09a207224e7c361128e00a2266c64d0999272649584dd0b5d271e49389129373030c4dc49bf8dba1292265cec31d8a0f64265461d8c3a29d24dcc09304ad02b605680af031905561ea83e114fa06544d88154936f1fdc75249b5925a16b24d5cad105c914a629481968da310ac36849a594fa108c1e143c994fa108c1e449a382222abc08949a1947a284a341c2490d05267e1828ad50605267653d82e915460b8a038c071053e065211bc2370329266e53e866b163e19a24cbc613032d2656001831b0329264e50f85d282ab000c0cb406794fa05540a1806703a9264649f81fc931f15cc4c6c92b1225262e53c86e50f1a193a126c9d3049926164c28a789313083439d443189ba10c23fcc7f9096126163d8846c8f8717e46f6417d90aa1f0c0be81968a7f15ec29f498394e6047c046811692f70a9405f835101c925e61ae8977812e0bfa2a9c5d90aa50d6611c835892eb29cc2708b070b9d2546415892b1229048e0918125150d08ae1538245045501ce039819482f302540bc44a5947612923b4c4ef0ed10b7e53d82df15be0b8238bc1a1032d1ab653c857314aa193a2eac6ad0ba90b5e4a8871685a30b5c4a882d08b3f1ab42cf416992a205a2374c1f10dd1171e42385c68567211c15942c7908e0b1a37fc8470dfd076e0f881da816b07c405a421b83e2211c0eb821a8d5f07c40eb86ae8b5307c40eb85a884ab075c0f8884704aa37fa15ac1f103ae0ad2140c1f103ae0a02149c1f103ae0a4a080c1f103ae040228dc1f103ae146c68846ed80161bb23a6c6ad0e9900ce35680328dc71ab437145c38d5a170a38ec2d70e391c6616b871885a7254416942d592a2396c16a497385ae3a4a3fbc2d71d2908ee3fb823b14f525be0af814292d715ec45a89108bcf179c53c48a786d229f221fca7b0326229c3f48508843b29cc1ae8117043a024c02b818c8493092421f4883900a220a32dc65b1666142a453c8a5114e064a4b4c42b07d923de49388f692bf13cc4e9886692bb1bc451e8a0692b328ec317873a92af29ec19c810892ab30fc2f08c3c917729ec70584451175254e53c820103c919463ce8650929f075c0f882810c7e0262424c3ef15d60fc239ac92512250a6e14d8dd71b76370a36fc735164e1cca26fc6df14ed002e0f88c9d129e002a16bce8906ee3a2a0f8ca7503e229da0ebc1d709be0b5a423c847109229ea4a8ce5f126e39724a7c1db01691eee3dd8a7a929715ec29e8518929315fc2768768904329f41238421078507d60fa88210ba5013e027801b006124f653b87450c5a03b439c493586820d1c5434781913a1e040ca493184820c3c341492f8fc61fec33748e591ca1992072c339066102e607280b90325030606080bf122524a62bd857f032520fe41f8a7a8f7b176c26c87bd12472c042d747d78a6e1f5a48bc5dd0bbe2a2247bc52d0a1123ce3ce84dd0885186653b87430c3215aa478c80b13311e8e53a89c30c3610da3ccc7990f46116a476c84f02ee2132474c4df006105162e981450cf11f4e53b879d0fa5036606d80d90b55125e5398543092d239e35986250d4d127624e836691cb05d4333445988d6116422b4823918e208a471c20714e523863598623045920e61a1883891bb0d0c0cb87f310a9236e51d8790905b20b442a48d5884a21aa469c87b10b123461a48a0a853b0a740ca447588ea115a111ca750d66184c1118af90ce1040e46381030a0d233e1fd8a86919b29e410081dc820703cc08185cc91971acc0cb48c99d9a3b3c2608ead1d6d1f963f2866e918f03ec07685cc918b3adc764415794fa055c1e9840a918729dc3a2852b0a0d230653b87970e8219f245dce13116f389c71e450794ee19dc58c867883ef0d0c2be8506839f14f43994101839e04040fb4821904229da458cdc31bad1b3e66286cf198d093e309879d049d227653d80810626042244cce33063e38d244aca750c261b3c32b48939d423ada448c0970221223e12982be911333cc67d44f7840e106a085ce3309ee38d207ec10b01fa142a442ca770c261e5c2b540ff843203fc28448838fd219ba437c1ab035a063242fc86b166e21b242ec4e910d5216626d89c70fb9)))) (q (q (ReplayFast.packedGroup 6 0x2a040df46af819a272435745a9819a27242d442b5819a272415a4281819a0a02080c0cd020102664e480988a372724066851a8ddb2724376400b9392002c6768d0489672bb425942e795da0b9a57dca811c052bde4e48ce894db272467247bb950238123dcc9330f7115963ff877715fa21b2277c4ef10cd01be03787ba82ef036417a819702ee19721b2c56506ca116a025c04b0061201e3a188068117022c08947bb8cf219f423387ba84ab18742e9421b83fe04a4536415382a6050a017c9c91502033410d86c115de0952015c02f0056068a57ac39914f5269624089a495e709141814af18a7a1e6a532c89f14c92bbe5118dce95db2bb453e8f1314863c52576cf1309063c522fdcd150bf516d62d88af70b69117e2e9845f0cf1272666d84df19b926c61bb84c68d1b04cc08946878d0e1a344724833936e3aea3cdc833106a064a337c0a5014218ec4d884010cdd1ac648b879b139107be11c81ee8b8f1ac42e34aeb84722baa03cc095055601e205ec919017a16b2192c3250ce12bae23083b095d315c441a89d495cb08bc1f746c78d861b1a556c307155a0c22571c1710302266a337c46104720dc41d84293832622a433741bd852603365fe8bff037a03345394ae182de05ec4cd4adf928e21ca56ec8af1bb52b6e0c6809505fd0a4e149810112aa30a256bc4d3106224ac4294ad594f6249410c48a79062229a560c40106e20fda38bc23b047223da18fc08d063d0c6e18d88ef0e2d103612f840c92ef29cc1018ac0846f12044bb4005846e0e64002819492f3091c24089788c9f29e43c7864e800b15440024ad394f21b943274ad18c3a19d2567c097158910262c2892b081224740658576959b09a46928d3a863f0c7c3444acb854e0632563c2a912612b1617f8adf060128465088a0692e722ec5194931873224c4182808d032923de47b8a7a8a1318b44b942c994f614b42844269859209a20ebc2c903ad171e16485c685130b2414446fb85921bea108c2c90421086e164821a84ab0b2412a4ac194e60d5415280970d1200a41cc4abf848e12e2284ca7b143e1422508cb2b14212af623d80f6941f159c5074abb8ace24ac48e47178e2e065255cc1d10a321bac53b48d588422352093ca730162049c08b49c794ee14b44e34ab794f208040ee40df928e037a55ac7bf0c5e14dc36f4ab394e6228e04b89fe855b0ab44518a7a95630c2402682fe955f10144768aab89ba29d2554c915154f2d1c48c44f9928e13e2552c933154713742d64aa1943e226c5054a9f84da10ac2474a9d854a0ab412843a3913e0e8a54dca7300b6206254cca551156281a444cd290bf618844444a9794e6016c08d49898836140c4c44a4d9132042c001855092a70d0c24a84db0fb91aae27586aa8caf29e44a98ab11199053641a8a4c81af035c0a6865689e320d42788866952b29f43338b490cd9132636b8a790f62261458b84c89527250c5464a918f7e18bc39f44fb9d923b2c27d8e990d912a3e7618ec5136629fa07acde31bca03d414e4a8d9252064c4188918903719c457c86568f770ea430ec61d14ed1ae605080a50f751aa653b85250dd6174a307c4eb0d6e1aa217ec2fd14f50c9635a86b9064914a60588a7285fb14a417e4089810a0224324860f0c52206a4d2ca7d02c22692226c93f08992a2e0458106950b1b9c37581928a8f378c2a38de48be3184c3a186b30c8d17ae2f585f102810b266a487a51a8d02d616480b5150632ea05ac0b519a52a0e6628cc7158e32ca540cdfb1bf20ab44518a7a94ff3b0c0aa8ec494e329dc50e85d290371d5440d4a618f621efc5308a78899f20c4267400d815a0032530c0cb14e5277e53b8a1f0dba141a4edca7306aa00a24e3ca77143e1e743738a6086f309e41bc81428a0729e4281841a937f070c4e3444b889629e24b9c145032d211e52184730ccd1fde51d86dd0f22201c39d47c78002024413c89be8e3b38f471f86091c3e1b0a37cc2ad113e29ea24bca73129a125a0f2ca790a222ad40f246ef8df21bbc68d8d1d1a262b2c68345af94ee28743ad40fb8b5e03ec2d6471994122cbc50842d794aa144216ac7c714ed0abe16b82ae85a30b5415742b385aa1c62134c26905650b2605a8cd4855f1fdc38e41f18fee3a9a0b4c1691c72394a0ebc2d1108e075c0f882ae858f0b1c42382c91b9925261638dc8915f0b1c6e3416982d225ca169ce5705a515a6066856914e51616066858514e51e963d28a768b0703342c18a72848719040c6822f048506e626f81b88eeb1dd453b453f912e149429f437b91360dea258c965100212c2453c64d1291220e4ed89d3114e0fda420c8291105209e1a888268ee70d44420476d899229e23a8c8af0ea11d8e132876286db0db4122876c83b3098c3b9400d801a0762115c26106fe08aa266c4d5099905561f181548d370dcc15382310b2d196e4ef8a788a6b196c53d42bd8db6147429a8518819f06b406782bd0d35170637485c094df148c2a0840c94db29cc045811694d728e45084a6994e6046455a811294cf29d426e8437080a08bc2634a65943e2832531c37f07020632329c6530f11298630685d294bf15cc378c7b10de21e4a52ec37d14f9296e53b852d0f3a169a52cc2ed14af10041f74a539caa0b4a528c4dd1099293627880de934308340ee46ab8d6e) (q (ReplayFast.packedGroup 6 0x20c413e4013828e054400948c594fa3abc26088c4834f069c5444b8b8a5a10c25c4c12503452e1e76a85c2827311c4543406d827201b25bcca7d08e620824f8ccfb13e22ac25a6c5c10c7e2b6a545ca73023e2a2a4d4c9a91d851986372878d0cc11dce43d8772964325944204b13941a2d3450446618cc22c4c31a4135987e30f409981348cd71d142b7413594562de409a450f8cd62c842874ad5915e2b525c2c13303292dfe0de8b7e8e73150c39c4b839be21c3a5c0c5c70c4229da357ca770d5e18842e34b7f8b822b6a4b6c96d10992dd61b88a588ccb1ccc332873a93f3373c2fc86c08ccb03cc332487f90fe2202302c2630c09239667d89f88f931b7455046658cca23943e48196904b20942e54577816215da164c93305910a6629b873c84f70a6413d46d38fd21b4a08cc08d02312cf649385b096170d0c5854135826a30fa3ecc94d0fb114d62798516843314ac59e417d81f2231c29a40ff81fe05f410c44d989b22dd25bec3430eee13a41ad42d39c7a0b4a1eec3dd05a52dee4a48dda96bb38fc16940f581ea151a585c4eb10d9237e311874316151f5646f87d490230d0c40884eb10bd2cfe61f84a318792cee241884704921ccc12f83068aef16142bb45b18ace16c2250c25f094115de2bb8918857f18bc472425384a60afa37dca7d0c5e1bea356ca790dca1e3c3564af194e62bc42e54b0b8e7a2c2c3e546bf93f22ac235ec6bd0d7e2a22582c10105992b566ed8a959be229b224bca7309e61efc24b49d79d463adc76785c300660a6413d8b530b3e130476447bb9b760bf237dca7d1482202c54a46a789ea1a9a32ece2d1c810de6028855085fb17442fc8b6285cf3b2417340a383420b6200bc92515aa2c1432e40158146027417e4013802e004c1bc400d80260054006408981361bcc04440118022003c4eb42c78df60b1a108c211058d1bfe37d86fe8967084437f429989660a62129c4b304a51c3e3dd870e95ef1eec70c4a6d8f76385a05ac0b515ed290e6688a6c8907120c5218a7c964f0adc59d417782ee29ea557cb3f14f5102641584088f8f021c3e348ef91de29ea24cc49914f1185630a8a748e3b1c7453d49a58b0a2c9a45dc9a514f91ae605386b88f731004557460791422d722adc7b914f5132632486068817132453c436d881629f2153c2a706d90f762ad88ba87b70f6c1ee82d896232c447624b7987ba0f6c0ca4b5996b23b0a4d4c9a91d89022e539812d01151e263d886d70f11086e10d8a7290e715b42b881928b9321ec2758872813302642e4488f8b86167c4474b778b860b9a57dca410a861efc31786de916f22dc16947759bde2bea0a2c6211a49012e53b82b7009605143ba4b758aa604142d94b738686288231bcc3f026630f2173c0330b3e12cc31b829905ce09ea161c35d058523be3f888ef15a9247e48f893b123504de3f8887510a504d661e8135026d2dc63b88791032d2c1e58381c496df097c10f4b6189ea21aa07ac1a101e9166e5b08a7287c33b0c762814107c60f842cd43b794fa1ffc1db866a8277346c09d8d1c96db07c475d425b86a2096c19d4155936600640aa4b6b900a257a4bac4e912e92da64d389168a1329dc36d856d0a12035606a85ac96cf09245624b65936605523e1c7c315f52d6e6eb8b6295fb38cc71a831986320c745434689854a03dc34443b783022bf21dac3b7076a0f4c03942899a7e0a2256dcccf14d9089e1138ada83cf080c0f342c385862d6a5aec52516b92d8e6f68afa96c3083c12542699a4a09a25afc9250cfd2d7636d894a843f1b6c10f4b5b81260bfa576c93315d909a66eb8d3b04d2370a5accb1f1d892d5e04c8cfc96ab02642fe431b9c6638d444c831a8c4f189c4d9853896a718dc17348f59b8a375a18dc8f506352d465198dc31c7a375c5a7ce27169337b457d8e1296871e3c5694b299c4e28fa558cd3b04d10c2604c8cfd1a1d01ce1848ab100e504de09b8a86963f0f841f1819495db0d0c58f47b789b2213a3b1c7b111c11c763fa8a1b01fd185635986150cb1156e70a8e270e3a2bb471e40af80aa02bc3b143658ab60d922f3c6130cf9138e29282b686770aec19d80bf0661133e27184ce89331edc2f38b2909311b0635d86c0967f29dc29580fd0a0d1b6636c86db03252cf646f85349347268c53945a594ee28a42d2406983ba01a42884b3b94ee1e743e987758eea065a3fdc20301960772343c68711951f963fd87e48c0b0aec19d80b2875b18a4302425587620eb42338254967329e40658812966f29d435986130ce1008601081a4966729dc5148b318c361572596c0cb08952c9e2b98567089629ca2d8c9471231035606a85b0964b249c2d647b98a5a1ee2447c0330c6e223a4cace331c6a22644ca810a95fb05d457e4b2394fa18ec33585390ffe189c0cb4b1f8fba136424a489186aa224258dc2b701fa065a58cc933087d15962b2819680971b9c375843e8037006c0254b159c660c6471a4b11935226bc5444b0f89e61562584c57109a616b257ec86d15fa21c2581c1fb08352c0644b893f12312bb62228e0891031d143a188171102065a447c4b305ce223a27dca7d1d5a3adc27d46e18dc20b9a540c5671393250c48c445f900612e20ebc0db08bd033654080cd1392075a4a7c9c9019a253a360ca810d811c3e540870e837f) (ReplayFast.packedGroup 6 0xc9a1acc40108560fe20a9c34906b1051e0a38152827b1e6c49f8866826304c409e451794f611843c0408194f602045da413d827a15aa15fc2bf14f9138628b84e101b6065a180c74b06010eb63f383ac85bf29ec233823905bd2d361b48a7c966b00ec1174b2b86d20fd2399c101037a309c0578c128d3b29f4210837d0d390c9e239832681e71cec079873281f329cc27980f882bb05741b64b0d8f6a1e742968b0d15492c8653a84dd0f450b6e27386b705b52c2e32087a68acb1dc43c881f70ac92bd632083ec88af09e422b4abf91560d62287c50f14f90f6e1ed812291cb06bc53b8cf111c9124e0f984928527064c4018292957729dc50f852d0cf12a8e4a3882b157529ae10687b1083528ce202842507e900962418473004a1b7a3e8c7d10685289e044819293af09d400d496980a2046a4a7c26307f122961af863890a7213c59a885290bb10642148a86906b152401647ed90f60d6a3bec87b10b91d861248abe86b328e45358b2b140d011603e8045068a0d62330c8ab0cc224ac2b8844c8e6b28cc2228e3c8deb29e443786568cc3198448784cd14e91b3615280e48cc322ac49f892b106a15c448e461f85da2eba2e2c5eb162114ce13789688a3b108c1be83f488d709244058aac827311ac09c45198a3a14cc28c457794fa091c36644fb929e29d21c4c24701d5007e00f80190df2227c57a899e8707107c406411189ea13cc3f68110870302d40ed8c9c8117178404542b5976e29e20a2c2b50289027e04f8b0a86ff295439a40138cc229e2007c00f0025086610c8a7a85930b2453d4319817e15da180c9d709f50056052801485ff02045ce42c1916a1bd211bc2c10705089e10685c4840b289c53c41f9914a2c820e3c2051c6505e65a68a7481d7120418040e3916a1f32067c249100a200c11b8a7c802f005c53a8a550ae61bc200bc27504e62f141978319038e29f4197827504e62f1443788cd04da13cc4a3856701c6159c4a384f3038e29f4240827504e62f14437832b065a0cbc00b824910060bfc4d0877c802f251c06780870122251c27981c714fa09d41398bc510de20dc00b82490efe05e4492836914f601e45e340179166021c048894709e6071c53e8bc504ea09cc195832d065e20dc00b877f02f224941b48a7b0d9a01e43ae40cf9256159c27981c714fa09d41398bc510de0cbc41b877f03f21d7406781d10a061e945518a7481c7038c2b381c714fa1204197827504e62f14195832d0492251c279886f176e07741068bc306fd038e219863d13b221d443d8bb703ba140c106837f0a2e065c11387a50336038c075875d070225bc30e8388844f29d44a384f3114e1f9c0c9861f044d0c665db8a72844f08341018517177d07e653e83690ec1005e0b2880310de07e453e8481155a089c1c086cd0a0610540f98a77083e03dc18c801714f505e604d894709e629f413a8273178a21bc19788370efe0da40bc8bc78eba1d860af896f07ea0e541b64179819e05e40e88a7714f6287c21f41c7978a09b413a827306560cb419788370ec22f24279894712be09244028bc7041a2f2c0e38bc69797089c17f819d12521df25e4c32f04ea09cc5e28bb714e52f1e43781dc8ec324fc3ec81fd14e613d404b8760978b1ab453b4bc38efa235c17f49db94e6025c4ed45a194761682504c40107ed124624884a488832c4c5048a7d06ee11025e0c46705c128c62ec8a30804706840114bbf919608b25dec8371751173e53985d901da173a561c37314b10f1e53e83cb15860f1a36ac6d50aa9081671a889904092eee2a882548c5b18b453b4bb994ea1834328462d8a4e18b25dbc20310de0772054c94701512ed618982e4976701f44dc4bb1943a282a5d7c40106e20fba321ca550c852eb6539835d02252cbe597872f0ad52eae41b85b0975310141f74ba786c20d5448a4b7394ee29ec50f87b50a5a271c2b8856d087d2a4e4158b729297021c041808515251bd637a894a974b229c5d1c52f03252e8649587bc973f1b7451d835296ef29cc092834f022d11b653c86e508d905160a28ab0886b24fc21a49ab9c7e28ca4c9c34f034523de07d88ca911b264c53b488b94e602b40c68055023510ee06a843a841f058410781ca8d3f0d240c983fd0d3d190e44f8642834f205c0d3488994f6227c47b46fb943a1d54509411994e6047c08c400d8126003227dcead1d463adc27d8ecf16ed19a641589528b2f05c40c0866883d7223444581ea87070e0c2cb405d94f626ac171405999f63454444404d94fa274c37d4047808e29a402e805905c5011e023804d05c52cc653b879d16612e76189808d023e02aa28dca730f7e159c1bfc4f30b9505160de86e919762b6c67e851b028a29da122ca7d048a0dfc45d4b9b94ea192c111468189ba270c3404b1196223b0a5ccc37706e2282a5cbc36908460fd24fccdbb13f12e5631f8a748b8b097c2e28110818b0a940624a9994722a625c9c39913392a9e51d85370e7d19de53b8a1d0ced069e1e281a692a32a9c4a8453993ce27bc29c488d902e22340f54aa5926613742d5452385ba2aea150c52315490a76150829c9723249416e867e971f06fc3884b8d8a4628c2148c2170521056e30e815a80ff287c03f45a58a5a16925c2ca1f1625022e539808b17090f263cd8a0e84fb29f40b083c882a3))) (q (q (ReplayFast.packedGroup 6 0xda41c78027007e0c5c46783f6807f29f4210836907ee2b6c0478a7306ba29f4123848106161be41c4802708420da41c78577119e29d40958043029e29e453b878d007e29e4539835d162e161408b820d08d900fe01f8a78808729d4021892b14e629f44ff8a4b054e2dca021ca790ae6113201fca5515a5009e539835d011e29f4240824706d20f1c2108577043604a40e681ff0226009c01f8a7306ba086c094808f03fe044c013858514fa091c1b483c7084215dc18980ab0df2010c0c6806b07ee29ec0cf836907220e5c53a8a77143e1ed4477814f0aaa29e2055c31314f6161453e824706d20f1c210857707ee0e4c53a876f015a1ed453b403f87120c2c05586f9007e0744121818d14f601ac1fb8391072e29d449286b916e6053c53c8bd314ed2fb646783f695b729f4136836908420fb2541c36106a2246a0f7c61d0c3611840f74a438eba077a4b4ca73024225a20dec1bd15b6290c54182cc97d729e4065820703b92fa653b86211599261636b89848dab136c36a4be78b8e2e545aa4bd9993a04023c0ca7b054a1e021e3ca7d08420f1a440c881102d25e616e8bd8858711cc12382c289df020c3cd84ee922b244c48a86f912f12c863ce8b2097cb0b345aa48d986c224fc563423d80b608f243fc87f100d22064438880915b24fc45688d8979f24fc5e74a2994ee14b45148b3097c720dc12e893f01a52f8626e892b109d2c6658c8a7a8203040456d8a4315062c125e3cbdf1976290c5e48c9f16092dfe53a8c9d0c7e2dfa108c6ed04211ede3a287b694db37cc5364af79be62bda387cdf30e1d25266f88af6915f25246ee4701915e1c025d9c8af1bb90e061c08cfe95170e04680400b8702002a05ac0b519fd297e05a8d008bfb02d400544fb89f617f22e0c4fb19f906f60de85c08dd306f437441018202170236cc405084a0fda1d6c6d9075925ee04d8bc686b309741ac42938f360a4a2d2c5a514ed229652a8a5e896b100425a43a58c920e92156c56705590c1e45583068af709b44bd41c79156071a187c57b061d189e1528a8a88f3189c53e42df943e0b7a1fcc2a907f1082e10588a4849b093453e402588f200925d5c2ab1765007e455801e813f027404f49d7884a2eaa064c0c913ad22a64a188a912391b4e53d88a703861b4c0c94aa3973e29f2399c95b173d17961fe8aa282f31ab40bc42118dde17920bcccf10dda29d45f18a551a660e0467f86ef04220a242f88059193a076c0bc8bc90cae1ccc0d581ad17c12f8e53a8cf114be1bb4699838119fe1bbc10882890be2016464e81db02f22f2432b8733035606b41178a5897c308bc52c45e58bca08425efc1010dd10ae615c80b28be3341c31085f08f0b29543c686d70ae61e125eec0b5001634043774bdb867e1d722b2cb070ac92e0653b852d1119217622c885c8b5316a45c047a185761e825ecc92b0ae6245240dc81b14e91aae4e986aa97af10145dc41b1836211d25eac64b14e92f4e53d8a1f04321552568c1d115a117fe51586370bfe1672555c92f100d12d62028aab09692e761a1882c8ccf1a34333485d90ba233c1fa46679332199c1ea83b095170ce45ce459b94e6016c2cd404b8a4a012a39ec45b097a21c2339c7970ce5053e53980b104062a2a09fc13f029e1cf22aaca751196192c3c68223032e136c1d985550c3a10141d44b9394f60aa45c94bd185760c9a069c0d310cd2f3e4158810979b0ddc1884b3394ee14ac5994bcb89ba03ea5bcc19303361d72595c42316551dd62c2857303b90eb60c9860d07591aee5b1877515de1aea186c7bf0c520c32412ca730af614f44124b1d906e09b43bbc34306b6274c275877694bb09741ac49238c6218bc52e8b7883ab09cc153415994fa05641e981d48b67248c2d9460f8c1e2c743554b2f86ae032c1588330955b29cc1aa8116874b18a41d248eb9c6623ac71a447d94ee1b745978a0a86c7080c210836308fa18e22b1ca770f3a158a39cc3fd0949195651e8738855b1efc32a41c7855a227c0e38aac860f0ab444f8307062629ea2d8c19d0c81121624285b08cab13cc4a38654979332cc31f8bbe8bcb0164144455f8bca157a47bc8f70aa903f615b80fd11952eae27a829508650de653983d107a60b641aa811b13060de2543c415083e2a1a4d1c263175525ae4a3896a806f24ac01b451986c2251c4d1430f916a14620e3c30f14f501ce03983ca8047008c0e344f19016274c278470591561be44bc47018e021c145778dda958f11cc5634653925615cc52a8039006e194a5e3c947100a1e6c4334bc588562bd2166c1bd0599175e2a1894d0bad1ede3a1857d0f6d193e2b9864e97870d0c3dbc7b711b92ac6454844c91cb29e469988e515612efe65d8ada870f0e1c7614bb794f603dc4ce4b8d924e15b45c64bb5884a0fb25cec01701651e163d887848a63154c2984b5b89f230a25a6c64b14e92d160d4845a914729cc1aa88a2965b2cb453c46df8f7e150c36f45f19a2634a2182c6230be109666e785f916b5017e53987bf04b10126024805f06091fb6493852d0b6d0b0629082c089d313a43f6444d92561132069c0d310e12a66210826d07d91d660cb88070a761cfa323c7590c8d245648a8b4512251d2e1bb8a991699017653d839900b90f9649983e48d1b10941fa405194e6014434643f988c2) (ReplayFast.packedGroup 6 0x1bba3a6cf010e991b8e78086e28dc33c04370407380e629f21b7c85f06dd18e620f86388933040424c43598f3a0d62071c56d01c51b5636a8a748f131fec53c44ef810a13ba18bc31714f9013e137804e861f1bac18741df83be18d22e0c1bd0b811cde1b484230e6d18ee46188388be729042f945838c76160c0cb476f837e1c4a12ccdbb04b11db64a684328adf29042b787d08bdb24ac5e145c588b6217a0f4c5c50bda07a23b1c869168221b23a8c6e50f1e194a2adca7b113e156a20cc3fb08320fd2249c6a90325119644f8a0e854f10a4153434787fe11941a384928ca31014328463988f618e211ec0930479194e3d886528e9f09e41fc47378802253a382c401080a19a22abc2a5002e039224ec807154d0c6e2ab88eb0636136c43d849c8df70ff437d46cf9b76373c2fc8ad480e7065412080728cd3249433441a5937a06920a7c14f0b8d09666e1825885230d7c148413b8276171a363c23d14e51ae670f874f022e38aa348ce1f0e2a1c4471584451c1204a208bc949022e2bda2facc3f0bea30f2340cb3f0d5d18d66e78b7b0c690dbe1ad886d06c22d9a0aeca7d06de0572333cdc51bae1f0a053c0a5014e151a31ac5f9152917ce2b78227038917ae53d8e0b088a1b1a2dbc2a90732267a14cc745053116ae4058be283ff29d464e86cf03fd167e51c8aa08b071fcc4be458181322fa22bbc6bb1c2515be52087908aab201c2aa413182621d6c0cb45558ade065a282cb6315ed01fe53d889b00fd12de20284c6896b118c1d841df96f6077a094cdc3025112665ab8b9488ef2d5c04c412d94e602340968112825322bc094445783a20b8221ec36106aa24421f3c263066a1daa1acc61b0d010ca65a98ed50b3d0ba653d823908c20ba2170ca7b04721184170429f90520a7a14dc89f142507a62f58a250be62c420efca95053629b203fc07f14f5033e41b892d0652244a064c5f119e6016204dcdc3176500c61b88358803b29cc1038a9680270aa428040018136035c53e801314ee0aec239800106fa09d422b86ac8027004c06b8a7d17a2137c0ef882906fa29dc25d83e7019e035c53e837d097629dc21e882903d2033c15d876b126e000406b8a7d08e60df422b835501a229dc009843d010e024427a84eb006223a406486930d2229d423484b7003a10e2064c43d01ae29f406782bb00022f44239837d08ae0d543b5893709ea00c406880c90026137c24c847714e9126627584f514ee11cc41488e9096a08342828a770342237c3a189310931141601688350c5a149c4f380f0896b13ac27984f514ee20a408d81b1005a2cda0f4c43503d20aec3b58937000211cc1be845701920d5419c8931034229d4414837d07de11a426e84b7078e12d41f6890902ca1dfa1f3ca7309e61efc4a38a170afa1e544f38a7508ba040c311834283d329ec3f488888063034401880e503d229ec53a846907cd03c62d580f11405126655d8a7a836317bc29385aa819f1ab453b401381ae29f45e884df05760df43d081b114f229dc15d848f14ea192c0098a5514f1004e009898b14e6160c1aa8499019e24244eb449994f21e3431a8013041a0c2e4488a7283bf035c21e809b14fa0aec0ef8a7d06fa29d400082bb08e6141453c87b117a2137c4148a77130a1e3424c830b13d627d449e83430aaa2404416455584761fac3f185548a0b0df43ed827508ad13de084893714a112de3ce8a7683bf0df40d881de8933126453a44ad8c961d8a24cc78d1735026e04380910136119c2308505163111b62028b96887b035c53e837d04c6295a1e3cbcb08790e5e6e285d0871308343d981dc86c718b459140d781ae1ab453b40d793a6024406b8a7309e625ea06bc0d706c607e41fc8a7a82cf08340f140d7871218bc4b289d3100a28ec4cc817b02ce08ec1b1837d0002137c0da81af0892292c53b809f0fd61fdc403866714d61cdc1ea84050f4a0eac30e84370cea20f4076886d0d26035a1c4c0870122026c34f4363900a25944e98316860307c475d8300862f28ec256430b94f21b943b64303868a0b7a155c2ab15950b2653c80b109ed038607380e104fd0a9e23f820a853f1fac3a842979706045c387421b837a2f2464f4213848e12041ae8ace83ff2c145aa41cd99662f1a0a7cb9516a904a654a8a6d022f2bbc6eb402994e6025c014409594e6015c125408f8ae629d452a8a7717aa1e343c4406b8cbe223201ac5f506cd009e3d2878d0a21007e16e83e50325006653e845114fa091c21083690aee0f1c00c8551003e09ac3208095006a009a021c56712562aa201ac26d09f1009e539835d0406292c014401f94f229f41238369078e00642a88421071e007c539835d00a6025c0138a73106e09b452a8705131d009e14b8035053e044c0ff821317d9007e53c858114aa2d3424c8a76803329f40138adb011e00642408421048e0da42bb8159003e010c1cc83ed15ea20dc155892b15020c0a021ca7d0902010c2028027011e007c0358a76815b09bc25b40ab835e2782035ca7b124a29d42b384dd05921e7429684370fe216dc3098552808729f41b4842107e900fe1b4842104ba2822013ca7d08420da42bb8a73004e09ac01f820314960a34125403f94f215cc53e8adb004e295441b8a7312562452013ca7d14e6009c1b186ad14ed009e53e8421048e)) (q (ReplayFast.packedGroup 6 0xac453b86dd053229cc1ab892b0d5a032c597823f04da29ec158829914e629dc35680cb066224ac4f18a750f3a1374452837107da1094210842714fa14bc16e888b0b5a074403d423f924629d43ce84dd114a1234280837107f229f429782dd047e074416785ad094a2ed44d08b3a847f29ec158850108e209b4065833100f503c6293874501e101ee53d846106e20ac4280826d00d211a426388cf00f608fa14cca770dba09b43df892b12460a642b38ba114ea1e7426e88a7091a10e41b8840507dd1ef63ce87bd0f722f2c0cb4697964229d2246c5210919128634b84a115351cd63628734917b111432e440f888a1c4a066ce131c4e1e8416982d10d8605a4066410594e61efc0008105099a2f440c9853d081d21562a989ad16d2154a171cdc50cce215211fc23f05c50a46211847b05211dc641b87da83ff327460981ff0ee1176e17e806c8697176c4ba433186960cc2358c5670d622a22291c9431156148a27bc42b113108fe11d84f681eb3ab453e8e99151e03d45a488bc838f08fc0e342e79c4e0b9a11eca73040e030c11e48c986e22972460c0c7012904d605a86ee810b04d40174083810a020c2b886029133190424746658f7e29f4317845d09ce1992445ca7d0ae215b4252885d90ba064a252c57111150cce487857109490cc61998330912b29cc02981331759223618085c6911715b41a4478394fa1f9c3c1885d90120c5a3e8c4dd0c9a1f42150c56d054101b670f8e130d7201b2379c6f306190c06659885c819b0334180485588aa215242eca75193a18fc5f247938ae629543c948598cce384a42ace1f0d721c5441a406d9c4e01b241fc9d30c5e11721eec9d311cd0a2e70986c50f423a6470f86910d860f7414582b3151e170c44c816885373a6414d48298fce2382407ca730406032c4ed47f394a63a643898a3f0566170a252c56d09491f9631b85a88fa3192400f43e7854a0f9a33dca370cf5008e31b85f500451f165748a268ee3167427d476992e225b22dac5d90b69172e53984f30ace251c2e5468b8982291233eca7d100a29f41a485cf94fa274c18b45c39d32170a2e5ca730b9e28c22e1cea10fa223242e186e1111a094a2cbc62f13a613cc3df845c8a672a4c311845c825728f44e9880b0c5e0d244cc4029812e132c1a789ff005204ac5ac40358d6e00d228ec4eb127e07f214dc71305660b4c14d4517888a22f210dc6e904350e7e7058a7b10be0e7a22ccae9075900160028194885f22cc34543b1831a0aac579439f8c6a06fc0404125824a29ca1cdc9290b950d365ad810085cb2d6c58240819c3e111404042d596b62f7a14dceaf14fa3a64260882884d7287c36e8a3b0535061e5bd842e8213373c6dd8add04b204220bfc6e104a500161208004829f18840a7415183da2c0a0a1ca7903562ada084cdc30d221ae441a40818e222252038ce270cba01b616982b3105100c66dd8e1f04b2370c22a82970d721c543f9402b94ea023c0848a7905aa0ec4018851d085600ac3038925153e0dc42478533098e20ac135840504f2196c1068a3b0dba227c50f81a913f619fc527806d124a1fc441f87e510aa05443a7839b0b2d01b65b8885903d62562015c371011e29e428e87690cb6131c0fd820914f60aa420c8461068e116433e8771126a03dc040834d073e0b9403e8b0b001e050c28b8071030e05fc015806c8ee329ec154841908c20d1c5db47698a3a023c53c81b5036e114c585456589d215945be467d86e2217228ec08f02120b541d880d70a9e2e92018c031175e023c16a81090a3a196c10683b10dba1dc446d8947106e2b641b8868d16f914760478a79036e06d45ba42e790663b342e18713147e291c75081f11d6e0b9a16ac769143e227c33e8a7d011e29e4211837d062214743ed8405106e1b744928319004e0b543d4c8c30cd11da653d867d14fa11cc009467d811e29e453e81b7036a290c27c81088c670e4c5c9444984122eda1d8ca79035e195a118c57f0ed1088643f880e83c308841b341098212023c5398a79040e02c419f8813085606dc1b88af48213023c5398a75021229e4058820703c21e9432d84df0bce1ea4492837110561f140f98419143e113c22481a90c6608c433483430e0a26f4519882d04760ea41d8861d07b619f4460811b0e8e12f45b047c59666270c3e288dc8f5329cc0478a79040e196c0db81b516e9068e43e81a28bcf1d0c2f344558bf22522217c5f9170504260478a7914e602c4409844908a6113c22a81b7040e07840f987a9067e08c420c8108846310a4105410994f603dc5db82311116037606e80e702110d7e1af842e91d72f8431683429137382c4d586c317ce27e233cc72d0cf12256523889a8dab225436a48bf83d620b23f9c2b30fe522f6389865d10690a2e38a86c305662d74414428385160a0c5c447fb8e621fea44dc8150fe522463708252911b00cc434c7310f86130475647b39d421eca42fcdcf0bf21c2a36ac6d5032d1fce3908a530e9a20cc13d8ecd0fe520f640a8835948e294c414c72110661fee3a68ecd04a61fce2e186e08e4b22f445f882c82d338f40b446c98d923b2a0f8c1f10e491f460f88ebc8f8726dc39247b3936e3af23d0ce2d1c851c5671587148def38ac72145fd8bfa1bda005c00b0ded1bb637686f68ddf17f437747958016) (ReplayFast.packedGroup 6 0x1afc40a8b570d9e0b3470585011965095e04f82570e790a6e2fc8d331b76341c60986e90c4217f42598a5f0be20a243808dcf15ba2e0c48787b51c161b3c40a829b1c4e384c12c86bf19e233ea0a5c07b010211140298a4f168e24ac53a879d09ba123470f814b0746052c03d8a75010211140298a4f1daa34cc6dd8d0718261ba431085fd09662dfc52f85f105121c0434b8e99035218fc64e8e1f121e2a7c26287b513ba32cc7568e0b03d20b340df8b570e221afc6e188af00da0bf42e38cf106010e8e724818518522ba41a48b9f143e382c1c4c92b14ea1e7426e848d0a5e0b7436e8ed51a66304c3748b7f14be17c414481a9193a1884683834903260e2c49783a30d7e17042ce8389167d0e8e6998dbb18261ba42fe84b30e0206fc53a84dd0d2e32746e18129102a1fcc7138e1305fa171c24d8b3f19e213ea1c4c9a70609095e3d687f6830b24ac3ce84dd091a14bc16e86dd0ace12ac02185bb13b9052e03d8081088a3b546998dbb1a0e304c37486210bfa12cc5bf8a5f0be20a2438086971d32387c53e8eaf09820da42628e49029629d4495879d09ba12342968b09003e1014263414b9c1606fc3888835102a04a435f8cf119f502064958a750f3a137424686dd14f622242968a1f0fe21fa4584843f0fce0eb408782230711014e4958a750f3a1374246807b0dba2ba4029852f0e71014e02985f91a6636ec6838c130dd218842fe84b316fe297c2f882890e02373c56e8b8314ea1374415892b093601ec76a86971d3206a464e86dd010229f42608eaf00f60e8c2228e1f00a617e46998dbb1a0e304c37486210bfa12cc5bf8a5f0be20a243808dcf15ba2e0c3888a7509ba20ac495849b1daa1a5c74c81a90c7e327436e8a79054a052c59c8cb3059a2d5c35f8dc304b2115435c806d0536382c7138a65161a38545178a3718521a044fc414b94ea0da4574892b0f3a13742468a730b96146c2b38ba111e617940a584f30872097c0e8819d0c92156412b875d0db1020672484f9093a136461486bf14ca17045178a37167d014e03d892b14ea1e7426e848d0dba014c2978ae90e71014e1d18ed51a6636ec6838c130dd218842fe84b316fe297c2f882890e021a5c74c8a7d098a392429d808106ba1b7453a83a314fa13142108369048e24ac3ce84dd091a06a4296889f14ca1ed45528b09090628bc51b8569003e208456283cb080a26f4318825f011a15441fb84a300a620dc2098911090e061440b40819c1606fc04081290d7e33c467d453b89f229ca262c36915310e8e4958a750f3a137424686dd14f622242968a1f07461fc43f48b09087e1f9c262810f071316542aa432f9476284445988b508b1052e211836914ea06a426e879d10561b74495856709f227741fa83ed08da17743de832f17c20f5c1c4814a8a030dec3da44d994f6382c54a8080893b29f475784c10061020653e8eaf098202021bdc56711c61dd21a5ca1d0e650cc61a58a72814b029436e833086b3149c2ec87ee81f723b407d407b86b2295403d4363921a241c3bb435994ee0d6453a8a79134a1ed40558a7a86b329dc1ac874300f628044f58a750f3a184c2b5435986c601ec53a84dd14ee1e744fe83a51256123416e40fb81f60d621b1ca77125629d426e879d091a0d8c1b8807b13ea27f450080f108b20d0c016882d109e13ac0b28a3310d90d8e53b8a7509ba1e7403d89f5140224ac49180f100f6293c5248a770f3a0dc44fa8a01098e10143dc8be1032e07ac3af873b041a1dd21acc7cf032d04de29385b4819b232c1ac407b819a01ec415803714ee04dc53e8a7501ae14bc574819285cf29f44ad8a1d0dba28ec1b14137925611cc53a801316e503360668a750ae61bc2066ca77019a29d409b8b2d14e504de58689e114f5041612c8e1305cd033653b86dd06f629f406688db041a29840ee40cd86f629f451d807b13a629dc36e80cd08e22f3a066c37b14fa28ec03d85f91b9e34cc6dd8d0718261ba453b86210bfa12cc38581050436297c2f8828915ba2e0c65986dd1c3e29d464e879d09ba18fc1668b570d7e370c12c86911056045c09b8a7b1c161114066892b01e1033653e8ed50b2e30a431f862f13a63ab46598d330bf2373c6dd8c1306861ddc47c882d09fa167435789f9019904de26e879d147618bc36e8933026e03c40cb8aed0d56197c5c044718a761d14501437b87f229ec4998b7314e9041653b86dd00f62ce453987bf0002041453b8b3906f629ca082ca7d07662564238846114ea14bc082447194f614b4499889f143e09ac58d82b712ce1362173c8bd14a6387c22282e687671b7451d8b0711b50dee1fc8a75161a29ea066ccf101990d5e70f8445116d0b0e42b83b280f729dc36e807b113e24cc2968a750f3a1ed415182c306f60ddc5378b0906ae29f421083ed106e09b448889391282007c4de881715750b0e03d8a7714ea2c3453987b50f3a287c499852d05422c241b8835714fa0b0c1fc8421087e16c41f6401f94ea137400f87d117710d5e252826a80f729ec4f0807a866318bc3df849c80f720ac1b88a770dba01ec53a879d09ba0ac42b88775041a0cc41fc8a7a866329f451d84a512b214bc26383fd080a284c167c707086d0ac653a84dd006e24ac01c87e7098e101414cc7b911ed08fe45e8a5280f729ec4f0826d14f6))))) (q (q (q (ReplayFast.packedGroup 6 0xb44958a79025a29d43ce84dd13ba2f2c24685ad026e28e429782dd00a2293c04f8a750f3a24ac5e584dd091a16b429782dd06d21084063864d0446133c0cb87b907e9031e51c88ab0692044c50586fd086e10141fa409f822a027c32684cf0446065c3dc813306ee131a04fc8ab125629d43ce84dd091a16b451c8a7914e60d240a380c3018e08bc5338113013d051e53c8a730406077209bc019006104ce5708ae315ad0456495879d09ba12340d488a7069204ca089c70d096e10da028ca750a5e0b7451c81a909ba1e74455892b02a6014455f8601123a044c09b85230c9a07241bb836112821bf45398223099e13d421b851304e2032c0cb81150db20c84251413786d224ac54c8912826728e44ee814b0962202442a899a825b00c453c8567032a29ca04fc6fd1415022e53a8837105e0b741fb87e717ad00c601689e30dba28f4045847114ea2ba408787e700620da433e4031805a1b740458031147a11c4455809f089a29d426e879d14f2032c49f882b1256077410688df078e28cc408410f94ea2ba43ce893f1056278c1118343102212e457f8803077e064c22c810f0b29027e0168a3d0dba022c238893f1056278c455892b0ae229d43ce84dd013e12944e9851d08b20b1421c409f811600b453a84dd147a1b742388a7d06d224fc415892b0eea083446f8343102228cc427408b805a22ac045892b14ea027c3ce84dd0b5a1134041ca750a5e18bc26e879d147a1b7423889e3115609b4075808314ea28f436e847106ee2b9c5cc87830e121c344ac86870ce1020e0418425025a19342678223032e2004336818102f62b5a096c34910b9044e53a88ab141a054c48e8a150e1a193419240eb86d21084041409f811600b44558a7d06d21084041844c811701ec016808b0c5e12945cf809f06d2093204fca7509ba1e7436e8775098e083420282cf12b1022e6998dbb1a0e304c37486210bfa12cc5bf8a5f0be20a2438086971d3201ec0408c9d005a15c476a8569007230a40188a7d1d5e13041b48421010639244098cb3059a126435f8dc3115e0a5c0458e0b0252145c70982fd0b8e33c4180408b93c6007c20284c6810709b41f64053880a10e2028c08302a500e651e86dd13c624ac2b38ba10a8629d43ce84dd035227745e5830d1406229c21c85230e8e26f452789168063125c016c92b14f2014c01c882b025a29cc101809700622d1c524805113a629d43ce84dd15d214bc246849b0d3e0d240c981f9100a29ec04f802d13a620ac402809f125629d43ce84dd091a2ba42b48905058a10cc09b8438805b27745e58439005a0b1441d81a10c4a0d8449d886d09ea044c09985f701160e6427f824101d504de27a81b1023501ce2968b2480a301ec76a812d185229cc01c85f91b9e014c70f8d331b76304c3748a7d1d5e13040288cb30436297c37784b30e1629d464e8697059a3a6424c85fb05122b745c18073007217e46e78d331b76304c3748053025a29cc03d803100a2086c52f86ef09661c2c6148a7d14ea327465982cd093217ec1448add17061a5c74c863f09823abc76a890f1c920424678858080e71ed453d8e0b088a1e2436787111c9220f2028ca7d06d2120453c8245119a09f45cb8a4b072a25ba018c053025a29cc04b8039105624ac53c803114ea1e7426e848d13a62ba429783fd03261a7c21e8409100a0444559809f10da06c441d8438809330a45398b950fc900a65398203005100c6029812d14e6025c53c8203185200e4415892b1a6601ec53e848114ea0da409b87891c9200c4659820f0846055c0248053025a29cc53c82030ee901265d38a9d13ba012402880728063373c2fc8dbb18261ba45bf8a5f0dde12cc3858a751daa29f434b8e990c7e32742608eaf059a12642fd828915ba00c46788580826f24ac5b98a74825b00e4415805309f2251c0218a7d14ea2dac0a54043802e159c5d0892b06d229d4574879d09ba2f2c2468ba9087100e60298e1f1a6629e403d8dbb18261ba453a8c9d0f3a06a40de8a5f0dde12cc00c8137008630a401c8a4f1daa1a5c31f8e99032a1ed44ee8a7b1c1607a422282130d363ab43c48e49025a166c11e80c7149608bc0ad8a66825b32cc16684990bf60a2438081bf0e2220d440a812919e2160201cc07b00a629d400c81370086025c1ae8a79040624ac3ce84dd091a14bc16e80390ae212941fe8a3b142100e63da8bcb0b5a29ec0e887890072180c3f381930df2088c26781991372065c121822f0f72051c096419584061dd2021c92b14ea1e7426e848d0ace27742df8ba5105e1e24021413780a629d400c892b0f3a137424681a914e6159c5d0813713ba177c0ca8b47149e2e944538965105e24bc21c8553119621544de86250c26191c358419594ea29cc2b389dd0f3a04dc5d0807b00a6006449584dd091a06a45d288a712ca22cc21c8a11137a1452096c92b09a6020c2d981c7112a06540968307050e0a3c1f94257859a16020a5c92b0f3a13742468ba480a724ac03d86dd14ea1e7426e81a9091a014c527814b10562ba424d83a30c5e14bc4e9869f0692064c3f181650716095a1d1c07b0102111470f814b0bf234cc6dd8d0718261ba431085fd09662dfc52f85f105121c046e78add17061c4453a80531daa1a5c74c863f193a29e453e8eaf09820a6c7248109106a) (q (ReplayFast.packedGroup 6 0x382c699803914e900c634580308073111470f801b0bf2373c6dd8c130dd233c409a84b30e1606fc38880b51d5e29f44958e4914ee00b426f84dd0f3a123476a80531d32130441a80850d9e0a2402c8b7e806b29e400d802d006a00e4065804314fa1f640418ac9127e07f427a830a8107010c53e89d3006a18bc1f48082811727142e24043803629e401c8035005a0da404181ab035a1d7449f882b0fbe24ac53a84dd14ee1e742468ae9005a06ac0d6875d0196010c45181b1078210e2041c01b14ea29dc3ce84dd006a00b426f8a3d08e224ac415893f021e2ba424686490fce200c25c887b068610e446f8a330d2604f2036c82b0bd900e624b803594ea29ec1528a79003629dc01684dd0f3a00e40d581ad0106032c1aa892b012e20ac088875d091a2ba4036880f114606c40458405110600d40d0822312ee0e643248a7d08d61a7c41d8762806b13741a180350d49022e415884f10f610e2029ca1d00a5020e53b8a730106148449588f2810729cc01c806d803629dc4158947008629f402dcb6b1749014e4e184dd125620ac06388ed019900e653d84451c3e382c699801b0bf2373c53b8dbb18261ba468386210bfa12cc38581bf0e2232740de8a5f01920a2456e892b1056014c35f8dc304b23b5453b86971d321e7426e801b005a137c2468ae9007213040368eaf0a5e28ec4e987390692064c1fe80f1120e0d8c16281490609014e0de8cf119f5011e29b8358807329dc53e852f0f3a13742468ae90cfa064a00dc01b14ee29d45c58039005a29e453b801b14ea1e740da81b70f6a0a842b8864108d2007a01cc01b14ee287c53a87b50f3a0a842b8801f080a00bc53e836908420fd2017c4a5173d008e4608a728037006c3568a768037008c01681b5036e190453d8a7712560aa41b884610486066453a84dd0f3a11a42468697086e1874309860d05ba064c42688ed01f605ac0b2823b0a6215a41d58a7300360d7402b8047163e1544287821514f9008e53b86ad004629d40688a7b005e03ac04a8a72805f00b40d581ad08422262011c08301a222ac53b89e3004629e42b98a550f1e25744bc812f0409008e0418e4914ee1a5c74c8e0b1b76341c60986e90c4217f464e81bd14be032437f8a75114a34cc1448701037e29ec06880391852016c65982cd09321afc094840f148e370c76a863f005a137c51e84710f3a137453989e3125633c418085c70f76174470988bd14a6170c39a802f1456008c2fa80f506d2131c330805280b729dc06889e314ea022c29782dd005a137c51e8471007224ac53d842b091e09bc539820700b629dc53a879d09ba00b426f835d047a01941218a67098e018c30984050f72064407d86d50ad21282045ce0b1b76341c60986e914ee18842fe8c9d037a297c06486ff010629d44528d3305121c040df8ed50d2e3a6401684df01a228f4238879d09ba00e461489e31256392453d8a7d1d5e10842608369011633c467d86bf1b8604a428b8e1305fa171c18084fb08da17d44768997086d034653d8a77022a034404a86ac81a3387c53d84451c1629dc0418a75114a04dc0c28c291c9203445a38a4f15d20e22068ca7509ba24ac53b879d091a14bc16e832f06ee1294158409586ba1a6c495802d159206ac0d6886f149619040688094826f29dc0418d0718261ba431085fd14f6111470f8e491c1636ec53e8eaf098229d434b8b7f114a3a6452f80c91daa34cc37f82890e0206fc3888835010a04a435f8cf119f5045604184f914e503462b38146810b387c2228814810702140418a77005a137c3a58a55115609b45ea844107de29d4328870d0861020e0428a7b005a29e40418ac9035606b40688a7501d629cc0658095812a090a075ca770f3a24ac26e848d14fa14bc16e8567114e22a4527811481a3108444c4083810a22ac4958a77005a137c53a80eb09ba1e7453e8333010616b2042c085114a29d2042ca7b026e1a6c1a884451c3e24ac74c826d1c1629dc0168dbb18261ba453c8d33098a29f4756808510de2b24068804f012a33c44aa8567016a04d45d084b307c2051c6138ed5153e32cc10d805905121c040df871114ea327431f85a9028a370c45785da828f00b4564809514ee025c02b811d11d217842d94085898a29f4495826d14ee00b426f8a3b14ea13743ce852f091a03c416e808506ee259425284a917521f9c14c40859a66304c53c8137153e086c3748a5f01920a2453b8a750c7e32cc64e82cd16ae1afc6dd8dc3115e382c0948a7b088a387c68386210bfa12cc38081bf0e223b5453e8a3b1d5a0a9474c826d005a137c2478215084e105c33282bf14e630a43b5833719e207fc2e382fd00da0a2c0428ec2826f29dc34b40cd8c361e743f3875b019904ce70f85ea813f027c503402d805a229453a40718e2201c2096c42106d20fb2089c92b10562f8442d8950805b00b453b40c793861fac2cc409f96962832028ca7b143618aa018ca5305a22db43fd402d805a22ac0188051013e031c22687d90f1229ca063ca790ad2159c539820303b9027e4958a750f3a13742468051105600c401688ab14fa027c0188a790ace29cc1018774813f11345e5836913aa01ec3f38789100629cc5d084f3087228cc3b6407b94ea1e74111893f10560d0c5e784b915fe200c1df81930c1a1652028c03100f6) (ReplayFast.packedGroup 6 0x29d400d8a7d003e032c0688a7b0c7e022c0298cb3059a2d5c2fd86ef1a660a24163885f037e130474c86211daa39246e78eaf1a0e1afc31a85171c26199c2e38cf1060103ae36e8743049d034653e801b04c610041b483ee81172ba404540cd94e613e453e83690036100413183ee819729f401f801a81332a14264408b947a1b744f1804281031b745d8405f89da017a038c01f0072006c53e826308022122018c4d10f55007e00f8a770101007e00f8a7914aa15cc5a18a76803f29f400f80cb14ee006c04583e7006230a436e8c130dd200fc3218cf1016a34cc6e78ed5143e14b41b484010472130474c8e491d5e014c659821b00b233ec108828910be29d464e863f0f3a1f4c166825501320f4c5f485ff16f601c42d482e2819729dc00f852d14362cc453a408b94ee29cc00f85670f6a29d2018c01b113e249c4d1836908020fba00fc01b019a29ec00f8a551a6629e406584451c16387c7578a7d18261ba41f38e491daa29dc0188e990982014c6788cb3043602d402c8cfb04220a2442f81bf0e2220d440a863514ea327431f82568063287400f8b4714ea1e7430d8ae900622cc423e85210ea900c664e862119e229ec2228e1f1c16304c37480b50be204d400d80cd003e29546998289058e032c42f81bf0e22341c76a8a7907ce39246e78eaf14fa06f467d86bf0c6a021401889730cce171c5ca8b55059a014c659401f94ee1ab4045801b019a29ec1f3878f0dca007a045ca7514fa304c374801b14f603340688cf1026a02d42608e991a660f9c72480cb1d5e18fc64e8b7f00b233ec1448ed50116160416680531965034604f8a74819729f401f801a813f287436e879d0196186c29080e3116a1c6c395809e819b29cc27c8a7d00361004131884881971b7421787c481170b1c1cf40719b9e061a029c42306d20c42016c79d09ba24ac246401b8036229453a401f9056194a00dc01b14ee00b426f8a79003e01c4029874303721f043d68a7509ba1e743098305166e15ac21b818906e21a4c34a8bbd0115020e330841080a701c400d801f06e2020c0298a748107007c0388a79005a29dc0d784df147a11c2038c01f0036020c06b8a7500e227f453b84dd0f3a24ac2468458812b271c43940839b76006c6e78d3314ee00b453c801f035e304c3748cf1016a17c41448add193a06f44728dc304b21ae42fc813509661c2c5c1869109be29d426e84530c42341c0da81b701063a6404a89330a5a1ed44ef89c70afa20ac2018872812b29f42608ed51d5e387c53d8e0b088a384c713835705a220cc3e18ecd111e2314750897302d23924361875d13f21f6c4464071803e006c03880d714ee29d426e879d1256123422c8ae9069101c60168a7709be24ac4158071012a14b444f891f1236251453a84dd0f3a2a9415189df0936058c305409580e2392476a8eaf14fa006c2fc8dcf1a6636ec60986e914f200b400f8cf1026a12cc3858a77035e02d42f8828915ba2e0c53d8e0b0d9e130434b8b7f1d3223940824071805a007c2298a79036e06d43ae892b003629dc53a84dd0f3a2ba4246800103261f9c5d48bb8807324ac24540358902025c02a83b0803f00b401a801f14ee137c53a87b5007212942cf4039805a00d44998a770a5a287c00f8a7509ba1e7426f85070a921f4c53e83690036014a00fca77006a29d43da89c7003e07e4439401f803629e401a8a7514ee1ed434b8b0d14e615a400f802d09be287c29687d312661e7426e85070a9200e41a180971c920d5400b890910561c14088888310d500e62fc8dcf1a6636ec60986e916fe297c37784b30e1633c402c828915ba2e0c67d8e990c7e327476a8a7d1d5e0da42608039021232cc12b401f806a29dc53a87b5143e00bc53b869714fa1304757801b0bf2373c6998dbb18261ba45bf8a5f0dde12cc38580c905122b745c18d07006a29d45868c291d3218fc3ce84dd193a3b5470f8933005a137c040882b15d20a840d484450936007c2368cb3059a126435f8dc304b2042408b8e4900e20a6c70a8a6513f228dc5178680807311b43b88aec806b29e400d8a77005a137c01a84f9125620ac01c8095091622ac49f8a39101619845278a49089a152c1a48569071614744c884b909ea1e6422d80c71592046c2fb845b10ea21dc31787ad0eb21af41c240c78f5a15ba04ace0b003617e46e78d331b76304c374802d19e204d4259870b037e02d453d84451c3e00e401a84f9185220ac4958e4914ee137c53a8c9d0d2e2dfc26e879d0352126c31f8ae90a5e016467d848d1daa0d24144838b0d9e02143f98e271c2609642c08281167e1ce40c5838c810729d43ce84dd105624ac50e89c30c36158c2d7842c8073006c01a84f9185220ac4958e491c1629ec69985f91b9e29dc01684df1b76304c3748a7d1d5e00e424588ab127e293c5248ed5089a152c2b8808319e202d409a84b30e1606fc04a8e99098229d464e8b7f09ba1e7431f805919f60a2436785171c2609642c082cd050232cc61f8c3d0bea11b42f78438812b15a4415892b053e287443985030c221e94538856b0b1a0d944294083806a00e400d88ab089a15c4415892b127e152c53e8a77005a137c51e847114ea01ee1b4882b00a6237c03d87e70d2a1a4c21a4053927e20ac408834314662f82021ca1d0eaa0d4a01cca7b006a))) (q (q (ReplayFast.packedGroup 6 0x21cc0eb87ec813b22c404e411d869e0472041c84b0f51006e09d8015803e058a007c01b0802055c53b800f002a18bc4e983e913c61984041834902562e7c1ea859082c7291c5a4823f01c5055e00d840106e2055c12e83ee82af003c53b89e3038629d20a3ca77143a1b742b14137828a058a071c8330f86051a039c4451c3e14140428a5305a22d240f740719b9e2dec0c44049924e227c1284047948e0612016c721008d003e007801b14ee29d400a852f15d200fc043802d032500c63d98030801f29dc3568015001e29d40248a77005a29d2024cae90691003e0078a7714ea021c0bd400f8036014c0df801b14ee005400780e314e60f9c1a582391c9201cc705844518261ba467880b5193a06f402c8a75196618fc2978ae9114a0b341fe8d330512065431a808514a606cc74c8e1f18261ba467880b5193a06f405e8b8f148e32cc1668a750c7e065400d8401185229cc0078a770dba188400a8a3b0f3a13041b487c3026e094c37081450f6628fc7138165009216a42e38a2b00e20c041de8d0708ce055c46841b3810e00b40c940e381c613e20c2c721010a011e09b8a53008e094a071c1bf003629dc00a800f047210044a3856714ea165c36e8a3b0f3a098c152833507ce1cdc0d9876509ba0cc45cf80e3030a07442ec8617038e065c47e83b680e7003c53b801514ea287c017807283df389c51f80c2839317e45a4417f83e2051e0a2814702fd00c6061803109823ab20e3c01b07ce13742218a72837f29ec53a892716e505ee016845882af29dc3e685210cf103563e0838c819f24ec36e84bd102e1eb44ac405d96da1cc409b805d04f5002651a8008806307c401840c396da1cc409b825300bb1b840a28149037e224a023c1c90dc100c609b81451121003e00d817b011e29e402382070186003c0da861e801f05ec53b808f14f2011c10380c306e2006c200868d14ea1e741bd8b39006207bc15483f90ece1b742418b8114ae187c007805d05ce2bac0ab89fd13de28142e980cf08ad00c61bd882b14ee1e7400d8a7b124e14b401880d50c3e06744df89eb03f9055e53b856108f207fa02ec4610552006c00184d700ba0e640e889b505d1011e0478a790036011c0db81b50c3d011e00d817b14ee023c53c88c914e6251c2b38371002a10043468a750f3a055c0e381ef055202ac1fc876715d61b7424183b305820cc45c08047032e1ffc2b084ef0691071e00d8371105629cc53d892703b212120abca73128e159c53b879d038e29dc50e861b02ad071e53d83f906620b9a0bdca7502f629dc00d840106e2102c0db81b505da0fba0e1cae9038d05ee53a817b003610041b881c304ba0fba0bdca75002629ec53b852d143e227c3ce855d0c1a05ec4f6801515d2064c0b5884083ff201c0cb85270ce907f653b8a7b0a5a1b7444f8b26838711cc00d840106e229dc00a862f0f3a2ba40e189f3143e16441d381c70a7229ec30e82cb0a42033433789b3032e07a433a41c395d200544e9862f14ee1e7400d81c303de157429081c683d31c7c42141c394ee1e7400a8a7b02f614b42ae860d0386064c4f6816b100a211a0e4c833028901ce3ce84dd00e5071e00a80d7174506fe3458e9883732a2c3ca41b197b22a2a0cac47717d1030e53c81b7018607720c8c93f09e1062e1018022813b141404e41898bf204520c3cdcf11ea0422023c2a90ace006c0238757062a24b41744185925616ca02fc05f14e504ee4f888b0814f2d240b28de5014e04ea0c0c3970aed05ee53d89270a5a228428582b70f3a14b436d817b0c261d0c38d417b924e15b421d8b8c82ef2b345a841659b9e21620b1c12f1126094c0adcec90651055e53b879d0b4a280453b879d113e271c35483c8821317e4282401f888a042200ac01f14fa006c00a837d045629dc356874f04ca295a00ac01514e6007c53e801b14f6227c1b589271346295a052c807032e188c39f409d810a294a048c09d0149021e04380910cf9052e10b847b06bd00ce767803282933b3c5c341479d9a1b8a0a2cecd170d04f675086ca826f3b543a6412f9daa175208dcb830e29045e0df8714822b2e0c388410f8e1e1c42084c70f0e2504165ab85fa81f71aec57b40f58d763852078cb631c29038e50f8bc081b3179c53b40d1906208c2066c6eb01c5032e163885e817b084442f4015803e006c53b86ad002a06dc0da8b74802b29f400a83f9003d022e2bc8887102d019e53e82a908e60df44dc831107de1094176808b00ce10dc12489c1137612f43bf408b88e62364563839906ba1a0c433401594fa006c11a8a7b14ee14b44938a750f3a2ba4045893f112e278c4e38a1f01d6064c3cd801502ee117a045c01b003e29d45748a770f3a29ec493808b080229f411a852d06fa227c4e38a1f13be222436e80eb056e142c38b85091636191412a81930f36000c06c83a902ca154422384b906c20c7a045ca7b145229d200fc01f14ed01c661f8a2b0c6e162c5dd401f80e2295400f801b0ae6099c372874b14ad01c653b8a750f3a034400f88ab019624fc045852d124e02f40388a4f1492278c493852d127e1e744e389df03261e6c40184b901b221fa05ec5710179022e53e80cd14f6022c078801f01a222ac2b4844c81e3006c11580f104ca0ad2078c01b06d2295a045ce0b18261ba464e81bd14be) (ReplayFast.packedGroup 6 0x48a02ac01b14e60074215848f106e29d400d805514e5048e50f892503f2181c1a989671519047653a86dd0a9e229c3df8ba50c5e0d244ac892f173e1c0c38387f709b610da086c5f91c162d3c44d403b8d9e00ea02ec05d0f663ab4260817e81bb227c5c240c585be2b441d340839b9e2dec03988f50b8e2d545ca40378dba287c041401b803629d2014c873006e180a00eca3b13a60ecc55a8a928037006c01480c5003a04ac04b808f059202c44c887d909ea044408682ef05ee0372062c01d00f202c4047814309ed0076014801b005628e436e8471115604ac00e80c50056006c095801d147222ac36e8b1315f602c4103835d0d8e128412f849f14061a3c3818707103503160c889d302a615040e28bce803b1b7457d808f1492293c164801d13a624fc405882b10ce12e406986a310fe256200ec0b1040e1b1c00e82f305f60372014c01b00560d2c014842b018a01e408e8ae706ea19041f8411d811e03140b0802881cb229c0bb40c58052006c058808f059220ac02a80e9003902be26d836680ab274c29783b3114e153c27980910686064c4028ade805300ac0958e0b011e031403c802906d208bc75680af00aa33c404b82a7068e3a642228e1f040e34cc1648627193a392416a834d016a016405e8289171e1b3c523808514a6038c7618ec507b20f7c0724029811e00ac0958e0b003600a406240359056251c5b5817a805333c403c82a713a6373c1a38e99088a387c05882071a66196c16481431056189c20c81ed193a296472480f703b636ec09a80b50bf20d34259870b00b22e3c1448a470d9e0214529802903da0d1c15380f700f2025c1038481006a039423183cf03760faa014cead01c63b0c01484cb07b628841a0834f034503960588123023a2112062c01b005614bc51d80e506ee0da45cf8ead010e28640c2802b06d2021c756801b06ee2e7c1ba83730c42341c2228e1f0a5e04ac7058207011e34cc32d8cf1193a1bb40ed80b50be20a240658b8f018a0d140578b3505bd03160ab8339121e03142668b78830b28442d08199045e01f4181802b003604ac70580b1040e023c69988a7099a25a4485814b03090396015801b036603941f386dd0a5e20ac57480370e7105de2a78738829720ac06a8ec31d8a26a45ac89af1366067c067877681cb17e46dd81b30c42341c6e78e99088a387c00d802b0a5e04ac70580b1040e023c6998cf1193a1bb40ed84b3016a1c2c2f88b8f05121b3c04282b302c60ce4152889d038602c4152835501ca09d404782c903da1064103865b068e006c095802b029605dc34480f71206242412f89570f8e133455c849083873ab40e180e306ae2d244588acd0fc204046148ae90bc9070e5ac8a8f012225a20d9c6211a0e3a642228e1f0256382c0478d3300560b2420c81ed19e2327437681db016a17c414480cb171e070c1f380530622295c7248ead0852291c1a380f707ce39241a28e99069a09dc3f08acd0c6a06ca0e1ce1f0256382c22286211a0e02c4047820719e21bb464e81db016a17c4699828901962e3c41582c900562d1c36e8e99003614bc6dd86cf010a0acc0b18339120e243c2668177010e064c2a782bd12d21ddc0d0884b08ce1e020d9c08514a6038c76184cb07b6264a0bbc2a506aa023c16481ed0f4a106436e801b14760d1c09587db029603dc4ab868903a2097c30b8a030e8a2c720b1c5f91b9e39241a68a530fc205dc0184081947a0202016cb8f0059058605882070cb6050c0d68bc48037023c164801b14fa0da43d381ed03e6081c53e835d0c72091c211838f0832211407b8935050503be09481631599006e00d8a74807722c456e80148037006c0298a7c805b291c40a802c8037058404782c9005603bc3d281b31d32373c6dd808f1a6632740ed8cf1016a17c41448add0256382c36781ed03e628f436e84710c42341c53e84231d5e02c410383690982006c5f582a50522075420c848f01ee09d44ab81d10076185c0c68bcf02ba1a8436f8378837f2ba44f1807a837b20ac36f87bf0d42188c0fb8a20803717e46e78dbb03b604d4259870b1c920d3400d41b3947a1b74238882b127e287430c87a3179e136c42840ef94ea03bc0b0c08f059207b40f9809714fa12040b082a70162081c1b4841d1176263407b8249079e203449a834f16ee2e24088887d0c79063e50e8b310a421f120c2ce1f088a17e46e78dbb0c42341c16a85fd09661c2c5c7882b1c9233c405a85f105121b3c0428a5305a2038c74c89c312561edc0a3417b905625ac453819282c70d343f041579c92373c6dd85f9069a2b743f0826900e503be53e83691c3e04ac70584450c42341c0478cf10dda32740ed80b50be234cc14480cb171e0b2453e814b00561b746e78423062236ec3678add010a29f421183110bf236ec3ed8cf103da07cc3d28dcf1d5e106426080f7027622c456687e1069a0cb407789568277382c0398b491c920d5c196895705a2074407185a71d3104ae04782c9005604ac53a8a1f0276055c1bb8b9e82af10ac3a98a1f098e0c442028082827700ac0958a1f02760ddc5cf413b94ea04ac015808f040e0b2444f8a1f0ea62c4c5cf884b11861c1441583f5031e1ddc4828519099a097c10f8348825729d453e879d124e14b450f8753138e014c5cb882b080a1ee426e83e50fba)) (q (ReplayFast.packedGroup 6 0x341c00584b31b9e1c2c705801d185206c406482890d9e1dbc5238a3b0dba29ec53a8c9d0c7e14bc5828309159a22c45a488bd14a600c451f8e271c3e06442388ab10ada01ea069cead01a622c45668cf10fc103be0e68cb314ea327431f8b050611034e51d85f90dba382c53d8e991c9200540398ec31d8a052c238815481972a3c0a0898302321adc10686a6816b006c6598b050c7e34cc3108d070b8e33c45aa40a9803629f436e814303d61d1c048854f0f7e28ec53a852f174a0b744b2892f023a00dc33288cb16e22be44de869903c100be6dd8a551c9229d464e863f0152006c53a842106d229ec2228b471d3211441fa8837080a047453980b106ba00b4017811281533abc00d8cb30c42341c0058d330966076c5df8a5f01920a24380842109820da453d84451c163a641fa807f159a04a4023876f0056294c45e81810b8e28f405486310dbe30a45828cf116a902a6410836d05f20bc41c98391133901fe0ed8bbf19e21f8201bc52f05ba1b743df8ba502860b6c555402d9c9236ec65986211a0e002c52a8d33096632740ed8a750c7e2efc52f80c905121c047058837168e04746148b0506122b34094876f148e29cc53d89e9006e060445e8a53006228fc7138e1f106e0a340164037996632745828a750c7e188468385c719e22d52016c9d30c5e28ec36e893f0cc2202c23888f10be617240cb87f903060eb42a087fc8057291c071401b8056006c2ad402b8056006c53d8a1f005a00dc03e81d880a702c42c280a914e500de015801b14f600b40298a7d00fe02c401b8a7280ff00b474c8cf1193a023c0a886210056006c53d8a1f00fa295c132817f1a0e1bb41888429084a014c7568a7d08321b446e78e490dba382469981db016a17c414480cb006e29cc6148207059204044b481f310961f8457e8acd03be1dbc52380d301c6294c40a8e1f14f624942d5807e81a729cc5ac84cb069e260a01bc89f024500b6016802b003629ec50f807d14ea00ac00d8a7b143e1b744618a9f1056249405f808f006e006c53d8a1f0dba230c5cb80eb0e0900de53e80dd1476241c01b84e901a620e4425850281a720ac492856509d20ecc5198494806f00ac00d8a7b0dba29f406e8907121e287c5cf88c31056249405f808f14e60b241aa884b006e18ec1a18a3301a60d6c4c3898109ea13942a28b6f103101f61bb8369154501563308348805b006c53d8925113e20ac18c802b003629ec50f807d14fa2e7c1bb84191d5a015470f889f1c9236ec74c8cf10dba38240478d3314ea327446181db016a04d425980ef0402195c2818157038207cc0f6884b1b9e151c382834d02461c2c1fa805916ee10a414484cb15fa00b2077c01b14f6287c36e8a751186327403e8a7d00aa387c6788dbb011e34cc0ed8135096602d42f882890e02341c015801b14f6287c5cf83770832227c7248e990dba1884704812301de29cc08b82c9148e07cc0f6884b0e0a0fd4263842915fa20540b1402d8d9e00b203ec01b14f6249444f882b063232741b4882b172e29d41ff84190982015470f8e991b76023c6998cf103b604d425980b5080a3924310801b1c1229ec015803711a60d341648503083601640958d0703f608241448eaf01de2bf4380802c80ab00ac00d8a7b113e249436e8a1f147a2e64415815d0432023c53a815314ea11b400d8a7b011e01f453a846d105601520a9ca7d02a629cc164884b00fe24fc469880b0d1a0d0c263887082bb02c42c289c914e501f601b850280ab006c53d8a1f113e086449286dd011e00dc4a982c908361d0c539820d0ca9006e02a8a7d030a1cdc53a801b030a0a944e1833900aa29f4211834706d22cac20c848f03aa06b41ce83a1065609d40ae81a3031a07ec104807d01ee0baa00dc01b184e2f7c64e810117ba023c6998dbb0966297c0c2805514fa108c7578a7300563a6454f84c1091e373c415827304ea17e437a870b1a0e0324310828915ba067c0d98185153e023c00d805514fa108c247827304ea1bd43a98a73147a06f20d9ce1f088a045467887e1159a22c428280850566038c1ab8b4908ca382a0d6c18500aa29f4211848f065a0cac1b4841908da2cac1a38391072606b40d1892503f611220cfc185153e373c6dd808f1a66006c6138bdf193a040452f805514fa108c247827304ea1bd4064828915ba18846838bdd096617e4385882b1656130474c8a7500561d4c75788ff033e387c222811519e21f8456688b10a0a021415980e306ae2d247058a1f11a603ac31d41ad830a015453e8423091e0cb41958369105610642368b2b068e1d4c19c83910726068c0fd820901ee2edc0d68a1f11a607444f2863a835b0e441c982ea8347023c05f841b0c7207b401b8bb6833f061402a8a7d0846123c139808f04ea1bd451e801b14e62a7c3a981bc830b006c27c8a7282f702240bd40479c3e2e3c094804682ff195c37a81ab035a2b0a02dc82b128e016a0bbc89f16bd058606e86eb1721055e215815680ab006c539805500f2023c32b81ab09ee251c41581610e861b740bb853d02fe20145d28a7482ff13dc4af417794762a420b0c09113a62a4a0abc657091e06ac0d6864082a722ac51d86dd0f92249429f894b0691050e3df89588107382c6788082825720ac53986dd0766287c46189251071048e4a38a3b0dba) (ReplayFast.packedGroup 6 0x1884683800b03b62efc52f80c90dfe0a24380810f148e1c845828b550b8e03ec40a8a5310660514097825306523b244498a3f01a6389a08fc9e315d221cc3f48292823b36ec00d8cb30c42341c0058c9d03b629d431f8bbf14be032437f8d3305121c0436e8a1f1d323924222811d0226006c3178a7506e21b7450f803b006e29cc05884c7018e02d208eca7d1d5e130401d83f91b9e239467888c30bf20b9456e88b116aa14142e3801f13f2291c07a8721117a294c4198145025e094c1948ec9112628fc71381bf1c3d046641587770cd20d0c49d89bd0e4a205c4ef411394ea20ac36e8a1f124a230c07584dd0f3a2aec3bb849b1276205a080ca7d0f960c1424183d50795001603d8a7d14ea1b7451e8471037e005453a8b471492293c0578a73016201ec53e8a1f00fa28f436e8471105604040d0874311be280c10687bf04be041c53989df023e0484392829d0009040638284c6815f181c51e86dd124a1bcc4a1854305ba2a340578a0281a703d436080eb0a8d02be3f488be80f736ec00d8cb30c42341c0058c9d03b629d431f8bbf14be032437f8a551a660a243808015143e3a647248b9f12ca007461480ef159a026c0578e1f088a01ec00a8a75143e2e7c4b2801d14e602c43178a3b00fa295436e84c7018e02d203dcdcf00e217e44588a470a0a021403d40c78e86212c4c440b59056234c492863a815f005450f8b9f14761b744158055127e202c4e98541115a17240e282f480f7294c0188a3f1c4e03c44fc85c719e202a200ec6071749005652a801b003a01ec27c8a73185202c46788e490bf234cc65981b1039a016405e8e0b05121b3c6e78dbb15ba29d431f8c9d160a06544588015168e34cc53d8e99015602ba00ace0b14f63a6453e8eaf0982112c00a40af9c9229ec7058cb30362073402c82890d9e17e46dd8dcf14ea18fc64e8b05032a22c45a488bd14a602f456e801f148e00c40568a750f3a137429789d3105624fc40589911472147422684b9094a21cc43a82c5086e12fc28686130dba1d62056ce1f088a2ca203dc01d14f6023c00c802f14ea006c2cb402f8d3629cc058818b056900b653d84611d863b141f18632803b29545248a4f005a27f44fa807b0bf236ec00d86211a0e002c69984b31b9e1c2c16a8e0b14f63a647248445005e387c5c78a47015a00bc53d84451a6618846838e0b1c92006c00e8c29039a06c406482890d9e021452980af039a3a647248a7b088a382c2fc8dbb001634cc2598dcf0e16387c5c78a4709820fe43e188e519e222c45a48e27147e1ecc0a2812f04a60ca4764813d026627e42e380a8815f3ab474c8e491c1617e46dd801b19661884683800b1a6612cc6e7870b1c3e2e3c5238a7b003a30a40d881cd01920a24367808514a620cc3988c9d01de0b9456688b11692389c51f8893029200cc12983290d9204cc4fc8cf1029d02b653e8eaf09820fe43908cf1070217c414486cf010a294c4198145025e094c1948ec9112628fc7138b49116223945e48a74815332cc53a8c9d0c7e0b945aa402f90561b7449f802f1d5e29f453d84450bf236ec00d86211a0e002c69984b31b9e1c2c7058e991c9213041fc8cf1070217c414486cf0ede291c3908e0b1a6632cc1c085f105121b3c16a8dcf0c42341c53d8dbb1c9229d464e863f17920b944728b551162029c2e388bd13f2294c39a8833026d00be238862f13a6202c3bb802f11e101ee01689f514f627ac4fe8a55149e29245a3807b007629f203dcdbb003632cc3108d07001634cc2598c9d03b629d431f8bbf14be0324144870106e229ec23086dd1c163a647248445055200ec756807b1c3e2e3c5238037185203bc58284c7159a33c40948b55010a171c52981811066389c3988a3f11260524019825306523b247618393133a0c4c3ce862d151d00de1d286dd0766153c04881430cca00dc5d282dd0e821d1c0f589cb0d0a1a644978a89032e17a4057407b94f600ec317824c80771a6c056874e805f12e44d680c708b500b600d862114aa34cc5248e99007636ec00d8cb30c42341c0058a551a6612cc5a38a49149e00bc0548c290362073406482890e0229cc1ae8a7d14763ab453d84450dba382c7248a75193a18fc5828309159a04a43b7807b1b76006c65986211a0e002c52a8d3309662d1c5248a4f005e02a461481b1039a0324144870114f611147058a750c7e32745828309159a29cc1ae80b114fa18bc75683471d3239244f480b508ce3a647248dbb003632cc3108d070016295469984b3168e2924527802f015230a40d881cd01920a243808a7b088a382c53a863f193a2c141848acd02521dbc5238a7306ba02c453e8a3b1d5a1b74137802d080a131c1ba82ab19e22d542e38181117a294c018802b147e0e1c713899d1c3e0c4c2388a8e816b123c10a8417084e0c5c12680471d860f6c14a8861082620fa03dcb9f00f602d40c0407b9d32291c53980b1003618bc22288bd14a600c40158a3f1d8a389c4bf80cb08e2387a01dc07b14fa3abc26085f91b7632cc683800b0966373c38582d51c1629ec7248a75193a18fc5e482e514be03241848289159a00ea03dc5f91b76006c3108d07001634cc2598dcf0e1629ec2228e0b003a30a40e681b101920a243678add0ede034c00d801d185207346998cb31d3239242fc8dbb0c42)))) (q (q (ReplayFast.packedGroup 6 0x389c4198a3f006500d601a8cb3193a076c53a863f177e33c43f04035959a026c02380351c1629cc53280b10906018c21082470256013c1c7820b079a07940348451108a03dc49a828280c736ec6e785f90269013e2418a7d06d20d74210824710422b140318093113100d653e84c11d5e111472480471c1620ac0bb4033828a224c097804e805b1b7453a80050a5e28ec016861b138628744ad8a13116a22cc1fe806d0fce135432c86b70b061d1450180ed0ced00b651d801b14ea14bc6dd8cb30c42341c0058c9d03b618fc5df8a8b01921bfc69982890e021b742228e1f000a392474c80d31d3228ec00d862f1b7632cc3108d07001632740ed8a750c7e2efc54580c90dfe34cc14487010dba111470f80051c920aa42308035064e3ab401b8a73185202c40068b05002a00b400d8a750552118401a8327006e29cc0588a3b0dba287c0468a750dba287c46181a90066287c1b886dd098e230c382403381aa0462016ce0b171e04a4523808514a620cc4348cf116aa171c0168181067e389c1068a3f11b6256407988930e92052401982ff04f629fc0ad40d381ca29946148e0b160a03bc5c78acd148e04a40428a5300ba28fc71381810b8e33c45aa408d8f96212c0b34037947618bc29786dd0352229c09183fd069219944e88036806b3a6400d8a750a5e36ec65986211a0e002c64e81db0c7e2efc54580c90dfe34cc14487010dba06a470f80051c922394678809b006a30a45828b550b8e0e5c08e801f010a291c529808d1d5a130401d87c313f20354089810d02661ecc09e81450066013a046ce491b7634cc00d8cb3193a076c53a863f177e2a2c064828911ca026c6838cf1000a1b74297803518522c145aa86210b8e0e5c08e808514a63a6400586ff0e02007c5238a730162113c0db81b5147620cc434802d143e026467883711d321b740d4863f088a387c6dd8e491966287c461808d1b9e1c1432083ee811b034c7618ec5144a2a3c1f18003011a16dc0a5404f9d920ca413d402d86e23a642228e1f1b76382c0c08e27147e224c0a4803304f60ca476486c9026627e43208243009e00b41f74035836e06d451d862f114e048c01a83490076190410a8664800b001453a413794e6251c29a4135916203ea04cc6230f96031c3df8528802b34cc00a406d938601b43f384d50c2901b604c8192800b01b40028743028d04ae53e84210b7101b603680050c36287436e879d0cd501b600289c300d9048e3df81ce802b2b34077400594ea0054075800482431efc470411f8bf203ea002ca75002a24940028897143e20ac08f87e9012a2c0208fc7d5173904762fc85048217109422e402f94fa3abc00c84c101f6373c458400594ea20ac00a8005162e0dfa002c02f1c12006c31f882b0bf2387c0028015124a3a646dd8e49196634cc5a382d506322f245458bdd193a12cc172810505121c040858a1f0c5e07e408789531072046c355410b94fa3abc00c83690982373c3678add022e047c53e848109823abc4158e1f1c92251c07f89fd0056294c40a810b132a21ec08e411f94e633c40ca88b1089603ea08ec76102b103fe4538607105624941d283ad01fe1fa45ce411b8fce197c33186a8805f006c31f85f9000a005474c8dbb1c9232cc0558a551492293c16a802f1a662f246e78a8b17ba12cc385811b021e046208dca7d1d5e130464e82e5020a0a2456e80fb116233c40ca40ff943e14ac18786d2803b287c00e80ff080a131a07fc925105e1fa407f410f8dba287c461402f943e006404780ab005e2e7c4b2801c81f7387c282811b0056294c04286f71c122d3a057c01b0c5e165c53980b114d620fc3c880f309d620e2002c01b19661884683800b002a249474c8dbb1c9229d464e863f03b62efc52f80c90dfe00147048a55168e29245278d3305121c0407d8a7d1d5e130408e8609015e30a40778acd02521dbc4158b01021e0e5c2bb865d14a600ac4fe83a5023d047607d8a7d1d5e36ec00d8cb30c42341c0058c9d03b629d431f8bbf14be032437f8a551a660a243808015000a38247248e1f05ca0c245668129022e047403d812114a61bdc71381810b8e33c4054411d89823a647248a470e4229546998a750c7e32cc64e81db177e0b941848acd1b7620545298833028a04bc12983291d92224c51f8e27023a0602090ca7d09823abc74c8e49148e1c8452a8d3314ea18fc6598c9d03b62efc1728309159a17e46dd88330056051434e812f1b9e094c458832916923b24713889313561b0c360811d8b8e33c4054410f996632745828a750c7e188468385c719e22d5207dc01514ea0014415801b0c5e1b7450f892501d61e745c088eb03fa197c355409d9d32130452387c31c3e34cc6598c9d03b629d431f8bbf10660514097825306523b244498a3f1c4e2d244588acd19e21f8203dc3d5060a2932002c01514aa2d1c5248a4f000a27f44fa811c800b01ec53e84c11d5e36ec00d8cb30c42341c0058c9d03b629d431f8bbf14be032437f8a551a660a243808e991c9211140028e1f013a01ec53e80051c3e11142608eaf1b76006c65986211a0e002c64e81db14ea18fc5df8a5f01921bfc52a8d3305121c0474c8e4914460b941848acd013604540158a53010a14141cb85c719e202a204ecdcf0bf20b9456e8309022a2b3404e802a81a7) (q (ReplayFast.packedGroup 6 0x33c430e8059017a0a240248c27160a11dc5f480710056294c0428635006a382a027c01b14ea165c53e800504c209943a780790059012643786dd040600e404b81cb0f4a1d24023c0c50ad500b600d8a75000a32cc64e81db0c7e2efc54581791a0e17c4144885f14ea165c3108dcf196632740ed863f177e33c43f08acd16f600b201dc26104ca165c3a78a7c804700ec011809f14e900ee011801514ea0014130826504f2009c30d86dd14e207441a282a914520b8201cc86f03cd00b62fc8e991b9e392453e8eaf098203ec47a85c719e202a2011c023000a00540bc8d33003629d431f8cb3193a076c5df8a8b18522c14082828910be29cc1308265106e373c36e82b51a0e18840778acd16f633c45aa85c7030e23d400f82331d323924523808514a6017405681651c160374012c02d14f9008e00a800514ea29cc130826515b20dc413c81dd06222bac034820d00ea004e13c834700361d3c0098a7d004a04e441f825f069e008a01ac82b02ed00863a38741107e13ac0cb887f0ffe21c449d80cf09860082019c35b07ba138200ac82b002a29ec44f8b3c805f1e5c3cf8322803311740b8862309c100560028015007e29f4200801914f6287c4d88b9e80330054002825d06e2295a00aca75002a29ec50f89c715d214b45378b18802b29d400c801b002a29ec44f8a1f0dba22243ce89270a5a2aec07e872f0e521cb43918353019a08b40b587e6805b3abc015401994e60054058844a802b29d400a8a2914f5005600a8d33005a00142608e9902f2006c61481b10be20a2442f86211a0e373c0e68e4919e21f845668b7b005e001453d8a1f00322e7a017ceaf023e23d42e380a8803310041b486dd14f6227c3ce852d0e2e09541dd8bcc802b00545148a7a802b00bc7578e1f000a05e4699801b196630a40d885f10512217c704862114e602c468380150c6a045c64e8b050c7e00b47248e990982291c3908cf116aa171c0b28e270f42294c4198145025e094c1948ec9112628fc7198e35162a0c7400c402f8dba29ec50f801b01ae227c01789fd0f3a249c55d809508b207f40f487cc805f035c0178a7a805b29d40028a7b0dba29f444f802d0802287c5cf8377003618bc4e988890e2e03ac3ce8ae90a5a13f41a482cb019a065c275806f0e3e20fa016ca75003629f44e98a3b005a27f415f80870dba29ec44f8a1f000a230c1b884010e2e03ac3ce84590a5a01bc0cb81e9019900be04a8048805b29ec53e826b094a0122014c057002100360db800c804713d4279812514d100661b8840107de0fd41328261083e105413c88450a21002e34b8e98800b0014011864314f500160118a7b005e227c0058925000a00a400c80dd09be1b9c375816105ba29cc0608a8304062acc07481e2805300140118a7b124a227c415867f005a00a453e8eaf1c12387c2fc8dcf1b7634cc16a801b00661bbc259870b18520734678805905121b3c08b8a75001600b4240802314f600bc44f8925000a20ac48d83610cfe29cc1018097024e030408889cf1566251470f8e4903520c6c40a8a5300561fd4028871d13860cf425780a311b900a6011802f000a29ec44f882b03f203743738028805f00140118a7b001620ac0298177089629ca005c005004600bc36e8a7b113e287c38c882b124a094401a8e991b7634cc00d86211a0e002c25980330be20a2438081771852037453e84c11d5e29942418377005a387c7048e4914ea03bc56681290136045c031802b0256294c03d8814806b29ec492851f085e258c05c8768805f008c53d889f124a001400d802f14fa29d401a89230d3a0f441e9882b018219fc48d8a7310b6219443182d9105a117411d820d046e00e201ac0351b7634cc00d8cb30c42341c00584b314ea32740ed8bc9151603241448701004606a431f802d005e29f47578a7b113e387c4928e09000a39246e786cf0bf220ac48f82e5022e246c1848945159a22c45a48e270f42294c2fc8a750dba287c3108d071b76006c461834312a620b44e189bd013a205c71a88b913bd00e619f821c806b29d401180eb14f500be36e802314f6287c002801b005e28ec36e8a1f013100be53a88c3035209ac4b2862f113e249441580d5123e19a441c89bd0d56205c4ef85250fcd00b60118a7b000a00b2011c0050072008a016c93f1056249444b891a8047023c34b8e99005e00b4002801b196634cc01a8c29039a008c0558cf11c92111470f85f91b7606e42598dcf0e1606c402c828915ba0454523882b14ea327431f852f160a06544588505010a294c02e8a3f1c4e2d24705889f03f200a2011c035005a29cc04b82030162008c083869b10de03a40f14035800a20ac253402f803629d47248dbb005a00d46e785f9007618fc16a8bc9196632741728033020a1bbc37f870b0d2e3a64017882b0ea100be699828919e22b740ca802e807702ac0164035805a29f4002821314e620ac253403396b606c2015ce99098200aa016ca75114a1a5c0168eaf14fa36ec00d8cb30c42341c0058c9d03b629d431f8bbf1516032437f8d3305121c0436e8445000a392474c834709820da401a84c11d3236ec65986211a0e002c64e81db14ea18fc5df8a8b01921bfc69982890e02111470f8e4907f200ec4728cf11b9e01c404d80a91162291c2e3811d0e4227e404280f514a6) (ReplayFast.packedGroup 6 0x16c00487af10f221d443b83650dd60c3c0cb83c51039005653d8a1f113e24940fc801514f6249444f8a1f1056274c453805b128e1df4025401594e6228c22586dd01ce037455782b906c6184c0164011802e12ea002c00510561d42002c0050022097453a80190a5e100401f8025002a004400c8005003629d401385970045009e2cb8a72804b00940148ae9010e064c0cd8ae4804b006c53a803714e5008e10180b108020d741258ab300f200a4058825d04721a6c11783f700720a140704019800a004401f8a7c802729cc36e8a3d1286010c2bf805e802300440588a73128e006c27980bb0b0a02dc53a8015000a165c3df8a7d14c608ac2a6819d15e20c44212877f00322352008c013002200141b88a568023009c7568a7d004a327453a80151a66006c65986210dba165c6148b050066001400d8a75004e29f42cb801514e6274c0098203012e008c00840339a0e03bc5668033168e292400d8597185200141a5840114e60354415803a8067111470f800502f2006c53a863f196632740ed8bbf15160414144885f1b9e2dec0c48d071c9203742fc8082805b0ad428181990f4a124a008c401047201e41a28ae50a06123c01e8011105609fc27a887d00ee0dbc23f846f1089009e002801308022122012c00500260094002801308022122012ca7d10161d942e74023812e2dda009cc9d14ea00546998005106e2b64132826100462d1c5248a4f005a29cc614802700660104013802d14e60014130826515b229d400a81ed004a09e41b88aeb062201d432d820d002500960138e991c92005401984451a66006c53a863f196632740ed8bbf151600b46148b05020a0a24002817910be387c678819500e2291c6e78b7b0dba18840118b4704c2099441b804510de074c6838b550b8e23d4084808514a6009451d8031015a07247058a1f14162ba407484a50a5a249c1a48919081a28b2022c0271c92005401984451a66006c53a863f196632740ed8bbf151600b46148b05020a0a24002817910be387c0ca80711b9e2dec36e862114e6008c5278a4904c2099441b8bab045e0ad432d83111a0e08342128b550b8e23d4084808514a6009451d862f11b620fc4ac80f309d61d043a38021032e1ffc01a40418a2221bc13c803b9c92006c6598b050c7e076c5df8cf1032a373c3108d0716aa171c47a8a8b020a0a245bd8109010a294c74c8445000a05e442f8e1f00e2291c36e802513a628ec01880ad0392382c50f88c31732282c3ce86451576129449383af0e8e1d2448c82ff1276033c5b284c310f2069201ac9bd0e7900ce00a8023168e00b40138033000a0994130886f00760014132826104f228f41a382390dba2b640f681d3008e066c02080451732282c188805514fa2ddc01a40478dba28f4002826504c221bc2388ad905da01940308311074e10944258bce80771b7451e847114d6237c01d804517320c442128bce80771b7451e826504c221bc23888df00ca0c442128bce806b0e0c25a8a86806700b45398033005a0014539826104ca0ad2019c01517561b7451e8471000a0994117865b0622083421288df179d009e36e8621000a05e4699801b14ea18fc6598c9d03b62efc545802d18522c14082828910be09841328dcf002a39240198e1f088a009c13c886f069633c46838eaf032a2d545bd80710b8e23d4084808514a60abc06180ad006a0722013c0150066111470f8a750c36287436e8621000a05e4699801b0c7e32cc64e81db177e2a2c0168c29160a0414144885f14e6008c5a3826104ca2b6441b8dcf056a0b5c32d80271a0e07d4425881f041a16bc0778cf10a8e1d043a38acd16aa2dec03885c711ea00ec4fe804703a2000c275883f0b46019a023c8070ef6063a01dce4906963abc03985a51c1500d652d8e0a8067001453a8023168e0984132803304f202044b0818e80671444016801514e61b7450e881f175624fc00d804d0046293c524800504ca20dc53a8a630cb60c44106842500660284275845d00a22352019c221100d00b600d84f3000a09841328ad914ea00541a28d33006a1b743df859714fa0da4188842508ba00b400d87bf09e629d4002859714fa0da4188842508ba18a441b894711aa1dfc0b886dd002a28f42a1843500661f5c052892901b6175a016c04f0e9e0bb401681ab12de1ca4013861d008d00d64a3801b09e6008c5278a49000a0984132883714ea005450e86dd0f7e165c53e803b009209e41be89f505ae0c4404c87d7006a207a024c01b14ea008c27987bf0b2e29f430d8947149e292441b8053084a23543bf845d02e2188c3ce86dd143a16bc024856a80a7001450e807d0621014631186dd0c3628745278a4905ae009c40f85af0093022c098403b8a0601e440f8a630e52042c188403591aa15e444040338f7e13cc1308265056a00ca015c94709e62dac4af87ff005500ce4a38265106e01e41768a63033a0c44212877f086a235c1cd402b925200ca011c005003629d4011802b0dba20dc4b580350b2e29f404487bf0dba186c50e84f304c2099441b827906fa0c4428880270aea1d6c21280df08ba193439386fa806b10bc0bd402b906e08cc011801b14ea165c53e83691d5e001400a803b04c2099456c8cb3193a076c31f8bbf15160d146998e491c3e1114016886f00f21204176815f12de))) (q (q (ReplayFast.packedGroup 5 0x327431f801905121884614801116f6008c2fc8dbb116214140048d07035203545828a3b03b62efc0dc82c710be1b74222801f19e22d542e389f901e222f40058e0b143e031c08c400b86963a6415986211a0e32745828a750c7e2d542e389f90dba1b1400582d31d5a00c40b486c3037e387a013ca7b143e29940638362804b006c53a80030b2e0014004862f14761b7405f8745131203cc501820d04be03a4556402384c61d941f383b9173d005e0878a7a802332cc64e8b051a66076c53a863f177e33c40ca4003800a29f41b480150dba29d405f801b035220ac0018a7b143e0044011801700261d0c311884b0132036444289e514d60f5c2d184070fb9008e53a8a7d000629ec36e8a1f0022212407587048027249441583430cd218ec4168a330c1e1fa408d4011918629ea003ca7b124a227c50f882b003629cc01187bf09e6251c303817d0fce00a43f48a3309ba2132001c00514fa0da400a882b14ea06a4699801b1966327431f80190512373c6dd8add0bf2130475781db177e06e4163885f0dba1884222801106aa189c683807f159a33c44588505003e000c6788d070bf2130436e8a750c7e32743108cb3055a30a45828b550b8e27e407888bd0016382c50f88c28007000c00282a5067202cc313835514fa0da400a801b128e00a421289d914660fd41fd802d0cd217e42828e0b169222f400d802913b210940128005128e13cc3df8347054a20ac0d48a7d09820da475786dd068618f43b0858f11f6248447f8817064600bc32a878b000e2af409d400398522c145aa85c713f203c445e800b1c16287c0158369002a2494152882b068619a4382863b0e4a20b44e18a3307ea000c307823b179e0ed43318254802329f4002844506d200544158a7503521304757801b1966327431f801903b62efc0dc8d3305120b1c42f86dd0c4229cc6138947160a0094013802913b228cc0088d0700fe33c45668b550026382c50f802b0cd1004e31085c713f2373c6dd88b114e61efc41286cf0ede029c45e86c505a60b4406180e302d23a6436180131c3d00b63df882b14fa1b7435983050e8604fc3e581010b7a28bc3b086731689002e36282d305a2002c071402b8e86026444289e507ae1c92014c4f30f7e14ca013ca7309e61efc36e8745026e14dc07c88c7121e242c2e6855f0cf6178c19140259056273443c8a20804729ec492889f143e20ac53987bf09e6181c090894701a203fc0be883906861adc25c822d02da122200cc1db177e2a2c6788058802b098c52b4009800a02fc28187a5002e29d429780151056006c4e981a90a5e001405f86270aae29cc01588270ee6) (ReplayFast.packedGroup 4 0x2fc36e8a3b002e20e42c9844b044a071427a8226800329d400d8007095a000c00280090002002453a80070c960042000ca7b124a20ac53a878d0c961ec436b8a55143e1e1c00085890b0e0b0c31d400994ea000c53e8007000a0ce415d878d0c961ec436b822914e61dac13982750e9d001e53e80090dba29ec50f8a751186000c1be8005017e006c00386050026000442589e514d614944144007800a00540034009800a0ce40018a7d057629d400d8009003e00643b5827304ea1d3a004c0050672000c53e82bb001200643b5827304ea1d3a004c0050672000c53e82bb00121dac13982750e9d00260028a7d000611cc15d86dd06fa29d400d8a730f7e13cc4a380150012002c3eb8103035e119c23a401f86720aec05f812111c229cc106800d17b61daa00cca75000a000c53987bf104a00043f34011800629ec44f8a1f000a006c1318605067629cc1b087bf0c0e00440008ac1084a05345878192802329cc27981371202208a005c82b0352251c27987bf0ef229f41a18a930ec218f446a89d9078618c411686b5119605bc0b98175105a24840d3400994e6229c3df882513ee00041d6400394ea000c3d886dd0f25000e001862f14761b7400280bf004a009c00d800313a618bc00280bf14ea165c5398355004a032c6e78d331966)) (q (ReplayFast.packedGroup 3 0x4002857b14f618bc05f86dd1476287c04780c6800f0004002857b14f6000c44f800704b60dc400e40078036000c0488001000a15ec53d8a1f04da227c51d86dd0f7e18bc505821508ba249427384ed032e138c1a44003800a000453e826d0259000653a8785000a29d400d80010b2e29cc0018605001229ec49280bf08960d54415862f01ae1b7451d8007143e005c3f380af018e254c29287a500d500260028a75003600042cb8a73000602fc225835510560034366875d067e083441f84eb13a618bc36e8a3b01aa06a43fb80f312b2236c3ff87410e8e00d4010400794f6006c3178a750d56165c53989d3000a) (ReplayFast.packedGroup 2 0x14ee003c0008a790dca000453c8a550c9e29e2000c009000e29d400080050af629ec36e8a1f000618141b880b5098d000e00080050af6000c51d86dd14f6287c136889f14161d9453a8377016a131a003c00914ea001c53940098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008080002000000004000820008000000010140000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008080002000000004000820008000000010140000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008080002000000004000820008000000010140000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 44, 52, 87, 101, 107, 122, 157, 175, 183, 205, 207, 219, 234, 243] 0x804000800a000008080002000000004000820008000000010140000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

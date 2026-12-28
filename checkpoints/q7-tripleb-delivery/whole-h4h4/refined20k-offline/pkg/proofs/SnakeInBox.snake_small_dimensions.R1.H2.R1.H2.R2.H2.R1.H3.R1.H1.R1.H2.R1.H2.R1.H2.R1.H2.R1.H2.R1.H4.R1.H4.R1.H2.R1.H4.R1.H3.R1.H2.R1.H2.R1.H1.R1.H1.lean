import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13866927e)) (leaf 0x13a26c4681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x150870)) (leaf 0x1762d459833)) (.fork (leaf 0xb614c2581b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14f69728c)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xb215422815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1438d6)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1578fe)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb296)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 45 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1be2844f897)) (.fork (leaf 0xde14427847) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17def42a6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x149862)) (leaf 0x1622a453889)) (.fork (leaf 0xee1642b817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x148e8a512)) (leaf 0x1822844e899)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13ae6e4da)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xba1442680d) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1776e72a2)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x153ea028e)) (leaf 0x3483905a0a814a28842024)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1822f45a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x146685286)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c428831) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1646c1298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b284)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x184f022aa)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x10315d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x15deb4294)) (leaf 0x1d22e454889)) (.fork (leaf 0xee15c23817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe615c29813) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x1101b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 49 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x139e6c280)) (leaf 0x1ba2844e895)) (.fork (leaf 0x19a1b42684b) (leaf 0x114a27))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14785e)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101d1)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145683286)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a21842884f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 38 [37, 54, 102] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x14227c4781f)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15aeae292)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae15c29847) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x149e8c516)) (leaf 0x1c22844e891)) (.fork (leaf 0xe616c2b853) (leaf 0x112a23))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31853) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb29a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a6ed2a4)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1566a5290)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xbe1642b817) (leaf 0x5702e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x11b806))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x147e88288)) (leaf 0x1822844f899)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 43 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d284)) (leaf 0x17e27c4b81f)) (.fork (leaf 0xc21442784d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1101df)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15eeb6294)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104177) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14d69328a)) (leaf 0x15629c51883)) (.fork (leaf 0xba1642a845) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3b472865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14f8ee)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x140850)) (leaf 0x1ba2744d81d)) (.fork (leaf 0xba1342580d) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15069928c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1aa15422815) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x144e82286)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc296)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xc21642b855) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x17e2844f88f)) (.fork (leaf 0xde17c2784b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x154878)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x159eac292)) (leaf 0x1d22a453889)) (.fork (leaf 0xbe15c29817) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14968b514)) (leaf 0x1422744c821)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca29a)) (leaf 0x1822c456891)) (.fork (leaf 0xf21642a819) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b66f4dc)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x148860)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xbe1642b847) (leaf 0x4f01e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d42a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144858)) (leaf 0x1c22844f89d)) (.fork (leaf 0xae15429843) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x185703604)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10915d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e6b5294)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14ce9228a)) (leaf 0x14e29451883)) (.fork (leaf 0xe616c29813) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16ced229c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3d877) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a66d4d8)) (leaf 0x1ba2f45089d)) (.fork (leaf 0xa21342280d) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43584d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x176ee62a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220438861) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152e9e28e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x145e84286)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c868)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1b21642b855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1428d4)) (leaf 0x17e2844f81f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15587a)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10e189) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14a8e4)) (leaf 0x1722c454889)) (.fork (leaf 0x1ae15c29817) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14be9028a)) (leaf 0x1822844e821)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec598ab)) (.fork (leaf 0xd619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e86c)) (leaf 0x1e22c456831)) (.fork (leaf 0xf61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a85d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 44 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1418d2)) (leaf 0x14227c4d897)) (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21b43282d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x153876)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1576a7290)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xee1642b847) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda19422825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x148689510)) (leaf 0x1822844f891)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 40 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1141df)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14b866)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b4758ab)) (.fork (leaf 0x110197) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14685c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x16fed829e)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec35863) (leaf 0x122894))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1386694d0)) (leaf 0x1ba2f44e89b)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac6786f))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f861) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14fe9828c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144681286)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe214427849) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1616bb574)) (leaf 0x1622b45588d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e434839) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 7 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 45 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x14227c4b81f)) (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e6f52a6)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1498e2)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f195) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14968b288)) (leaf 0x1c22844e899)) (.fork (leaf 0xe615429843) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1686c9590)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13b66f280)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x19a1742884d) (leaf 0x1ee3d4798d3))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1546a128e)) (leaf 0x10e1a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x87))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x146685508)) (leaf 0x1822844f89d)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b4f4)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1857032aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x10815d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15deb4566)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea35462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1141bf)) (.fork (leaf 0xde1a433827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c691520)) (leaf 0x1101a1)) (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16c6d129c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 41 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a66d280)) (leaf 0x1422744681d)) (.fork (leaf 0x19a1342580d) (leaf 0x2023c4778ed))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d234464889)) (.fork (leaf 0xe21b435865) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c841) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1478de)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145683504)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1626bd578)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb215c2a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x142854)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3103205409812022443084) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15b6af292)) (leaf 0x1d22a452889)) (.fork (leaf 0xee15c29817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14585a)) (leaf 0x14227448821)) (.fork (leaf 0xb615c29813) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31833) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ca38c62865)) (.fork (leaf 0x11318f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1696cb594)) (leaf 0x1622b448831)) (.fork (leaf 0x1b61742d853) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 48 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x156ea6290)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x148689288)) (leaf 0x1c22844f899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32462845)) (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 47 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14267d4f8)) (leaf 0x1be27c4b81f)) (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1887092ac)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15eeb656a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239c54869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14d693524)) (leaf 0x1662ac51883)) (.fork (leaf 0xea1742c855) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16f6d729e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1408d0)) (leaf 0x17a2844e895)) (.fork (leaf 0x19a1742684b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e871) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150e9a28c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xea1cc32835) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x144e82502)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18ff1862e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x161ebc576)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xb215c2a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe13c2580f) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a6ad292)) (leaf 0x1622a452889)) (.fork (leaf 0xee15c29847) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x149e8c288)) (leaf 0x1822844e891)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722d454839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x168eca592)) (leaf 0x1822c456831)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 43 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13be70280)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1488e0)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5602c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635469853)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1448d8)) (leaf 0x14227c4e821)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x141e7c4f6)) (leaf 0x1be2fc4f897)) (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15687c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15e6b5568)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b817) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14ce92522)) (leaf 0x1c629451883)) (.fork (leaf 0xaa14c22815) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14f86e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b617c2d853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 44 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13ae6e280)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0x19a14426845) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15369f28e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x145e84506)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x14c8e8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21642b849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x140e7a284)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1558fa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15d6b3294)) (leaf 0x1d22c454889)) (.fork (leaf 0xbe15c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14be9051e)) (leaf 0x1c22844e821)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1b61742d84b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x14227c4b88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b42682d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1538f6)) (leaf 0x1722d44a835)) (.fork (leaf 0xc21742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x157ea8290)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae1642b847) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148e8a288)) (leaf 0x1c22844f891)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 47 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1be27c4781f)) (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2444688b) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x160eba296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a859) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x18e31461883)) (.fork (leaf 0xee19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x111197) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1468dc)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439865) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea39462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1706d929e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf616c2984b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c3f2881087030f841ed817286ff168c2d580930baa05da192c3eb06490df664d8c5f12790dee6208c2486f3226c0ba437784b60cca1bac3331a0e0cb21b8c4cb098e05da1b7c22f19310db60048c0518ae32021b5cc35189e30aa1b3ca5b1ad2297a1b1cb5f16c205d21afca6b14ca05e21aec5650ced0d665678ad302f10c961f281728643326c35580c305950c6e238846f02e50c6652e8c9c8613118422e8172860f10dc21e8176860b451c8ab41fd83fa3e82181c1fd1f3d0bfe0fe8f9c85fb07f47cd42eb83fa3e620dbc1b71d6d0ba60db8eb485cb06dc75942e3836e3ac2164c1b71d5d06ee0dd8ea8857b06ec75342b583763a92151c1bb1d450a860dd8ea0837b06f4745429f837a3a2214ec1bd1d0d0a6e0de8e84853306f47414295801639ea148c1f11c490a3e0f88e22851b07c4710428b83e2387a144c1c31c0507260e48df2850f07246f841cb839637920fbc1cb1bc506fe6ea81f7037e371a142c1f71b850a0e64789e084ff324c3dc40ad991a02b2128cc5b049727d45cc42378fe225f2114c46b02e5088e64e8635042f0ef4214420590ba217c65542019f663ed40ffc9f7077e32720fecf9500023e5a0f9c94b129a253c4a88179039b29f45408caa838f08ac64c41c596ca2d9c0ba41c19bf637f4055c79f0156327a064c7b70192326a0dece7f02fe3a020ddce9d1d3e06d664c81b5113a326a0dcceb91d7607bc64c41b79d56060c75641299cd639a46728e3e8017002c7328e52801707f409481f11c4e073c70c81cd1c1207246fc81bb037206f40e081c5036e002c8aa91531b11002e0058d96836f06dc6d241c5838a36ba0e0c1c11b7906f60de8dcc837306e46ee41bb838e37aa094c1f1039e070c0e481cb1c7638f47158e251c2a385c7068e051be637940f981bf037637146e38dc11b6a04a46d941f39baa37440f941fd83e2073c0e18e4f1ca238fc0fd8e371c4a385c7018dfb199a37f20fdce3f1c52337471541f783ee36c40bd8db283ef06ec6da41f3906232520f8ce1b030238720e7c1c3039a381a0e1c1cf03e2070c0df81bb1bae37646e88dc51b8e37046da81251b6507c60e58de6839f07246fa41cd839a072c0e38de8839b07246fb41cb9bbe000c6f041c99bda05f46f741c78372070c6ed41b9837a06e46e541bd838206f46dd41c1838a07046d641c5838a071c8a991511b0d071e0058d94838b06dc6d141c3837206fc6e441b9837a06e46dc41bd838206f46d541c18382070c8a8914f1b09070e0058d92838306dc6d041bf837206ec6db41b9837a06e46d441bd837a06fc8a7914d1b0506fe0058d90837b06dc6cf41bb8372369c0dd81bd229645246bf41bd801636320ddc1b71b3506e60dc81bb229a452c6c041bb8016363a0dccd9d036f32446cc400b991a362a004c0091a76002a0d1c0091a72002a0c6c0091a6e002a0c3c0091a6a002a0c2c0091a56002a003c0091a1e002a002c0051976001a0c1c0051972001a0c0c005196e001a001c005196a001a000c0011966000a0bfc0011962000a0bec001195e000a0bdc001195a000a0bccc93191e329a0bbcc91191a32920bacc8f1926328a0b9cc8d192232820b8c00b190600220b7cc7d001505b6638800a82d731bc005416998d6002a0b3cc0b001505965a0800a82c7283400341619416001a0afca09000d0576503800682b7280c00341599402001a0abc9ff000d0556458800682a722b40034151914a001a0a7c8a3000d053643c8002829721d400141498f9a001a0a3c7cb000d05163e3800682871f1400341418f86001a09fc77b000d04f63bb800682771dcc00341378ede001a097c737000504b639a800282571ccc00141298e62000a092c72f0005048e00387290009047e00387270009047600387250009046600387230009045e00387210009044e003871f00090446001871b0001043e00187190001042600187170001041e00187150001041600187130001040e001871100010406004870b001503fe00486ff001503f637b800881e31bd400440ef8de20022076c6c3001103ae360800881d31af400440e58c9e0022071c64d001103862ae800881bf156c00440dd87ae001206dc3d5000903661e9800481af0f4400240d5879e0012069c3cd000903461e58004819f0f2400240cd878e0012065c3c50009031e1c78000818b0e3400040c18716000205fc387000102ee1c180008173073c00240b3839a0012057c1cb0009024e0e480048123071c002408f838a0012046c1c30009022e0e08004811306fc0024087837a0012042c187000102060c2800080ff060c000407d8302000203dc0e5000901e6071800480ef0384002407581be0012039c0dd000901c606d800480df0364002406b81ae0012034c0d300090196049800080c70244000405f811e000202ec08d0001015e045800080a3021c0004049810a0002021c081000900fe03e8004807b01ec002403980f2001201ac077000900ce03a8004806301cc002402f80de0012016c035000100ae0198000805300c40004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8c61188c9887b300141ec471f83060742329c1870ca508b61168c988427084c64b471d841a325a041c003010508261048c968e37083c64b42118422325a38cc17f10f90b3e1678c9a85a30b4464d42cd859a326a169c2d3193510ae2158c9c8e2f068c63d443388663272214c42919391c560048c808e27212464a471182fa1e2a387c84d19291c364218c948e17212c64a46fb908e325214ec0090df5013e0278c9683970a740e58e731cd239ac42b8c948e1338a43fa8e2a8397072c729420b8416325a383caff0fca2baa382c3ef07ea05ca381cc5d121617fa380c9870f3a205237fcc9903d206b40e346fd9932069c11c8234815b02ac05646f98ade05ca33cc6791ba5072e0e58e5c87cb0f9488d46f787ca44620e0c1c11bfd19363268e0e8deb0aac67782ae8de3277456146efa1ee2ffc87c46ed833602e4156443fa00a10fc80346eb9e7e254c7a046e9a0aa2b5482b46e7964a3252369cb0315d51b1e3a98a308d8b3dec1b28f788d873d347a78f3f1e823ccc6858f2a8d83401453690068d7f24f464d46bd8ec2325235dcc9f06e21ae664f84530a2a1242119c23319311ade61d8c3519551aa61d286970b451a960f1833d06610df664d87b506f91a3e31e81d90c110d961b28c9b135e325233dc27d04f605ca217c1e306550a7e020820a852b10bc64e428f917e23040ba428982f61cea0fdc5d3071d07c65ef8a32839f326c44c894d1281070e54a8a9102e906f626484c5195106ee802844f200d06de5768d6d15d1002e14f867b036e06ec0e48e9b037a0a3c144800b0386073c0f88e7b1cfa07ec14a8e2b1cd61fec6fe42959c06385c14a8e2b1cd6383440e8c94852b38947098e231c72392c7298e6085130a2471982950252391a147c29502520a3c7258e63001639f233dc1b91d890a7e76b8ec8851b06e476141c9853e0a340e58e6303920a3c726428d9cf2072c72e8e52839707247248e4703f606fc71741c9837e0a2471a41bf851a19ec34781c9039619e40df468f8382380233dc64d1c2119e633c8c951b9e1d846e84679993a32646e8806d1b9d19ce7c380071f1119be7e080051f8519a664a90890862422a332d0ed17d243ba32fd137034644e2148d13f00124502147c2891c720a4432681cf1c290a26147865f03820a2232fc64d1c2519560538aff193d0b2e1658c9a86ff158c1bf4651835208e411942fb9e7e0bec7a0464f878e0e24611464d9c16032470646419ffe404c80a9005200e3fe46918fee80a71d4c64680528c7f327c22a8399092108be5818745145508ae64c822b011208ba31cc18102ed18c661f88f9185518be1d983ef072118ae54985e08c1f253c4a6835e87c700041f1860e8c5329d46554611993a2964530875b0c1605e45388caa8c1729bc305460f87360e422efd0cd0bbe433a305ca7302f1181e3e987d502e9181664d8c950f5221140a489428357326c35881ab0aaf326c2ab8601817a05da0d5cc9b035615622ffcc231ade30aa114c46704510b5616a8c9a8bf7316c5ab8c22819f12dc06784bc8bdf2d3c5a881748283325442381410bdb21440bc45e584ba097c0b945e1987a2d1c61645d9999e0ab22e4cc9703b216fe64b8197047208422ddc2db032e0aba2dcc25f012916d630a856d0b4516c62b385a50b3b17542eb81768b3703cc07b81728b03160c2c081728b27183c30c8ca88b1b32742198431192915c653d8a8502f1157e64f89dd15f62a4c61e855c8283325442381411085157655d8c9e8ab71a142b586768ab30b6c169455785960b44045855585ba05da2a9c86710d232aa2a8cbad17522e9c5d5817910c2218c655454fa19a2ebc867454d95b22b6c0bc454996ba2f222a3c2a919920ab22a2c199071d14fe0ea83748a772c645938caa87af1aac1eb4535811205da1c4caa9071114ce5538aea8a63447435a911e807700ec64b452f8fb22bd2296c7df15522baa1f2d115222e0f946218c9e8a4f256c4aa8caa8a0333c411844ff92be32aa27ccb5b16b205d2216c42d193913de77a8f0a89eb3cfc1708f4089db214c42a841689cf2ca457a44e58f52250a254c89b095112d66a1884c89632b0c64f44af8bca32a2256cc9b18ba226449e89450f5e055425444ab993208d4679836e895331741b184a7973a35a45d044a5a202061c88144a196060eea24ecd0506550f0e1b083c2893741542669056893343348678bb9177605e2064c0c919291256814903c890742540c2909688c744842314475928e326a236cc9d0c7a10b21eac3d52255118e1ea912887f70fec64f445197522e9c6554431966a153c64e441798ae313c6554411865a340c194440f98ae26ac640440d973635f45cf44078fa61e2a1fec6e307a50fee2468d15091d0fae64c863d06dd0fa686685d9219d0f9688a8699222d0f5e130867687ab44940c6912687930f2464a43d396061f645968aec87a32c0c1dd43cf8dca2c0c1dd43cd922a244c0ba43cb86c6308a1e0caa507810f264218d4f10890f1e487890d02e90f165ab8bd284a32d5c12843c384e60ca21e0caa302e908d611a8c98877f326c4a38d61127d0eee3ec83b796522bb21d8c26706550ebe5338a6919550e4e4088d4f101d0e3e2d38d150b510e36554890f0fbe1e2a1c5cc9b1216317449e4389954e05d21c3c43119390e160c686c48707) (ReplayFast.packedGroup 6 0x326c16e80bd059d21263f88987109e1e645818814908f1e6c4278814908b05e41af89eb0e4d210e5a48b4b02e921064e7872c907f1ea44a7847588ea355c399483b939a1d3a414cb4910511f2607d87c890731aac35a8c228493090c124837090672eac5d681789063325c11e882f80960832416cc9b05a6335c16a4501993214041b746998d121a64612482993a61d3a37cc56d0df1208e355881f98ba326a40ec35b06e632a2407cc9f0ffa1f4405283fa901b0e641c84809808203e40eb8036900f0ee41c8480583320842401cc9f0d1202842444801934e326a13cc27904ee05ca3ffc39d07211ff611c823d06e11fee0d687228fdb15fc2be81728fd3325c312819d0fa7082467a820a8fa308e411e81768f9f02a424447cd8aea1f2e34286768f930d841a181d506691566061809d0ab11f1e61e8b4d18491f163f487108a5714ac5878c9e8f870fdc1fc81728f832d4c5aa81748f7f0ebc4aa835e8f7b418c832849b209240ac81a460ba1a2182a3ddd0af21851dde85790be85fb429484082fc8ed7416c8364769a062412a3b3d03120891d968059020840308047fa47639fbe3fd2339cfdf1ff519be339866e8ec33d147ac47599e8a3d7a3abc4a91e5d1d5678c8f2e8d8b3c6479a42c985923c2a0dcc1b91dcd19e67668ee68ccb06e4770465f9d9a3b82175c2eb0ed641ba175c2eb0ed24172175c2eb0ece411a175c2eb0eca40ca175c2a30ec6408a151c2870ec24032143c2010d8a3fda100c201050e0a8c1758faa840308047f042878c9a0a1c3ac8f708c9b192c3ab8f5a8c9718a43aa8f468c5312a433c8f30895312a43328f1a89530b2432f8f0c85930a841648ef6854306e41508ee283730a640dc8ece812b05f4079809f04e20252082c109020a12a2252cc770f7901563258054837f06fc3bb41f7837e39640fb864d1ce10a660df82990c52396a1f2c4a507c91dce25287728edf1dbc3b947b9a19643723dbd0c921b91eb686590da8f4f432486d47a5a15642ea3d1d0ab21711e8683c83028f3f414c8344797a0a241a23c8d05320cd1e3e82890668f1b40a481f478ba002405a3c4d003202d1e1e80190188f0b0b947f541fd9eca07f23c1cf6703f91e0679e8f508eff3cec7a8477d9e7a3d4a3bdcf131e49002e0058f028ef3002c78047779cb20a620dfc777037e38c23bbce2d1c890a46897829085d344b414842bda25e44ca146d12d226507260e48eea850b0724774400b8392002c77641cb850a3b420e4c777051a0ba415e81cb03923a623bbc2851da91dd61428ed2852344c414843d5a2460f521f2d11307c91dce88883e48def443c37b4771a21a1bda252d0eb09491dbe87484a48c23439c308476da1ca1842305d0e30c1519a6870860a8607421c18142ffa10a0bfa241d083090619a484744838906426a3b5d0590ed3410c3b3d02f0ecb407c3b1d0090ec33fcc362c2011fb90b967d882e485c73ebc17142b59f5a0ad2337cfa90545080617586c50cde3e9c1008fb68cdf19bc7e246c59f9e3f420fecf7703f90a6e7ba829a85173dcc14546739ede0a1a175c75905d619cc7b686c51ef919ce3398f8a8eb33d5c3abcf430eab3cb433ccf170ccb3c2432fcef305933b7c150c1b91d950a6673781f6837319340dc82c905423a447368298837306e475e464d9cae18a67168e40838337040e043059b7e0702148c3050522197c89e429185224512182c3050c52197c89d46298522450a252c4a521fe199487a44a5894a4422308c61121fa19948794611894a441a305c60b21f61994878460b894a4412181c3030cd2424a181c483213d0bfe17f866921210bfe241909c85fb0bf4334908c85fb120c84c42e585ca0bf41008fbe85fb19bc7e642e59f9e3f62171c2e305ca08047de42e58cde3f2a171cfcf1fad0ad615a82e304023eea171c66f1f910ad67e78fd485470a8c15a82011f710ad63378fc685473f3c7e941fd83fa0a8c3628f84854719cc7c9429b86060a6c3628f82853719cc7c8428b85fe0a2c3628f80851719cc7c7428785fa0a1c3628f7e850f19cc7c64285850a0b940e58e9505690a160dc8ec083ef07dc17182a305363a4a0fbc1b91d7d0706145864d03820a1c0fb82850cf110c62188c9483d3252c64e894f12a2253430889eb02f21d6c52d860b0c5106260bf81e9035a06223a8c33d033a0ab23a7c00113e227120d1c1a318f51d360be809d012918be000862e8e9305fc2b481930311176616d81970bb216ea2dcc17d018602522acc17d0b7115162eb85448aa7326c0d385588aa32e9c5d485530aa11d1e0be809f08b202523a1c17f03ce06bc0c4474180123202203c17d080d0e360be838c881f0024207473f867e0dda39ec15d02c228ba39dc4bd1a3612fa39cc8131a8e2062379caeb1aa62bca30bc32b19f20cba107c51b0346185c36686f283a3060c2eb81a9047206640e8420d992e0834674820e81cf06040734737928a326a39ac94119351cce4a18c9a8e6324fc64d472f800e26f2244c489193d1cb600089c4830f061c608418d831a31ca395ca5919391ca60d186f286db2c9c1b6439180020e4213fc0c904fd0d9e1b38c9c8e4f298464e472594b63272391c17f0311121e2438c9e8917122c64f448d891a327a248c491193d15860c28560891f123c64f472182fa025201bc17b006d))) (q (ReplayFast.packedGroup 6 0x284e64f8a13090d276e64f80a913b61a5c509cd25091128463448488941f2ca43f88ae8931b32640d48239046124fe0c181789167327c620893e8f430e9c39641cb860a3b7464c8c971d9223640e58ee51df11bbe4c687a085fb22cc4c682fc8c171bbc30546698dde19a2241c98d09051dd618287748cdf228433742b591420ad2325c3050382192c7af42e391420b8a3c2c8a10f09283618281ca8373070418281b883930c140e44287860a22840e082868403070418288a104011d5e18281c10ead18a618281c10c510a8e0e0830511420a8c810466583820c14332464d860a07043264a0b83820c143258f5885930c140e082c885430c140e082a085330c140e0829882530c140e0812889530c140e084a91e691dee005877a8edf1bbc3b743e58dde0f923b9c6ef0ee5184637786108edb1bbc3b647a591661e923d1c8b30f450bfe4c682fe8607263483d8302941322cc8534a07916642a24efcb130e2d0e9e4ef83a7193d28160d887229407082c01c82109403079c0f5817293ff0cc4671833293fb13d47a649fb88622ca45928c9d077a12da4fccc970686078c10549f793e2230a4f7ca99153605d2488cc5d187a24424f4c22d19f608d24f2cc97009a0d343f449e1993e114c26cc37107f5134626884d91951276e64f80a90d2e121a4ebc90b18be308a4eac33f0c2d274664f851907f5272e73588571cd1183e64f902d0936183a4e4c3610661271e0e083051dba0b224e2c439087632a24e1cb2115e9270657d8aea937f028c16e82ae937b32641b081b3046523be34b88ee84eb23e447f8c9b04ea0d8419949bb9fe232748099015137310fc7fc89b79fb63f8a4dad00f202210fc7ed876293671bbc86388f10f721dcc3b6898b87aa1dc4231898a8e631cc46ad86be93632ff45cc89f1135d06fe4d38909037d26be1478bc8929f253c3d48734933f1b8c2ff499d86ea17fa4ccc0fb067e1b8c30b49978a82114c25b499588622ca421449898c7a19243bccbdf17a50a160ff858c80170c143bc82851db626444c4800a850b0a14005499191b23b1a459d0a116ba428a182ce8d033e3a3a0e0c1c10ea60c12450c8a11166327a4c6d07f162a41f24c5d135052126260e581c8930b1fac3d78710930331745ab8c2a8c6b078c31a860892f7325c020861500b70674105403b80b600ec01b49758a4214a4654496d83da07bc5e5480584722012302c5370a1d0de664a8c9b0f52181435f875d06f125a646d887102ed259e62e8b57185d25962188b2509811916322863717a5258e4e389e70e59216e42d8ba092bf019c64a8b291939256e28c850e92b30ef42a084c092ab1fac3f78174929b325c4a68041043e21ca4a8cb4d185d25360208036826f1c4c09b870c9293317c61446b398be1acc260494790a21d2c44189459a8a204a449cc9b0f52224a4a1c85310aa32aa4a0ca7917b228ca49fcc9f13be1e742ae493d993a2d5c5fe8c5d13d62e8c0b08726927702ac3ce83fa828332540bc875b028124de64a884f0f521c4a02cc03b00b200da49ac6370c11055664d8b5718ba2ff444c81551741234e5ef88d2926328c4519875317d2082a203c7af080d24ae4fa8ba492532fa451641a397c6068a493c39d0769056e516815b1455248e3a9803703c2325a1dac3b50721247e64a875b079124760228036879332543da83c8812f02dc04b485b82b22e6242cc85b10b232aa48dc34303c60cb2059c0b302ed24661af817913b228ca480c901193524465a38c269203317445648fd888a05da453c361114d05560aa873691e3435c86c83e9217a4302477c0a9119523b686090d2849f3bbc1278ef091d73cfc4ae8f4091d3174c34f85ce91cf3b7432f46218c42238a472c5d3070b1a2c1c248e38d221ca2307d03509cb412482f41f799360d7c30784e4837f1ebc35f4129837e04a40fb48e1814a1f4246fcfe31ff1237664b81d511a9236e64f80a509960fea46cceef04823bc246bd05509ba415a46acc9702ee1f44023887291a72fa44628c9691a30a3417448cf9e2a3c72466c1ff0981232e0ce82a691931a1c33b48c79e7e25847a0454da0aa153482b48c5833a16a20a7c733029e1afa0a3c4b1028e1572461c9cd0e5922f61f983ed02e522ee137827102e522e6131826502e522de3ad8724916b0d0c0ea832c91673e8c1d38fa491433e8c4ef8fa48ba7174c45048b198be1ed41be814f0e6522be64e843106ce1d6c64a48ab929622aa456cc9b129a21e2455c951195522a68269062812f025c39048a783da0ca2452c0671011228e64e835f02f227a439348a18ba232a244fc3691951227678e8f32912b28b46b18a2e9127253c399489186be05e44ec81f0911f00040ba488d8f261c42197c32919ee0cba445c15502a21cda444cbdf110b277409eca2b027a28ca441c74b10a2205a43fc6150d1d1ec63d8871090fb0cec1ab837490f7213c3cc8814907f20fc64d40f581ea03e40b942d193aa1d3a167c2cf19e20b4240ec81d046521e644c873690ef09cc3e4487597b22f4a439cc970e3a33ac1094871993e0e8c26384908f7f0d7c4ad87be85131d14144486f8ab217940b9807d054d21b664d82db034e20b2435c1df02e521961b0833490bf327c34b819d09120a9c1ce85e490bb15a42b381728ab311ac07a8558909b06440e987229097) (q (ReplayFast.packedGroup 6 0x126263acf6b06a23da20e4c1c91dba3b92639d01d2036116c54b8c9e98e3433431790ce8c931924637cbfd193931b63f0828898d71a6c61e848c98d332741d684c101b20e1a631ca6d088a3272502c69b0cae30aa2bdc25d0af6281262cc0a9069a0a9c62acd010549314e64b804f069a084a017c02f042529ce28c8a7290030d9419a841104b62002628c50f0a3a144c6544c4d847e08ec6544c4b8f2a1c4203bc1770aaa029c034c077169e01a40734c478dca07b419a4c438cf62dcc3914c1f9d9219e464b8ef91df6236476d865e966703ec1a1849d893a0cb2559c45716662acc64f4c1b98c61c5260ccc5d11f230fc4a84c17867a22e4195472d939a070c39645df8002043c33d88bb0bbe326a432c25b10c930561b283610e65304614789a70fae25f2607d05f20c21ba48208766981b0ab458480af060d302e05482a69813116c5498c9e8ebf1d7c3ae8428980f1d7c3ae842c980b0cfc07d832a8af315e42bd8b768793325459783c898070ab466782ae98030dc45f84bff95261e02126c0a702ed0916122824d06e12fe654f8b2515d12fde34d87a497e73cfc17a8f4097e3327c2478ccf09212fbe34a872897d710c459283710e751e0661e87a48efb1e043be8f3f1e823cdc7958d0b1e512f9e22d845315d1281e57d8a9315e9051640981451021228619f826706692076008801704520ecc2a084b68f4b30946b08c2c8f4706543a146efa00a2a0c8034483827e04ec38543059932132426287fd103900e62d38211041600e42ce42fd8dde0bf2181c30305f90ad618187a285170a2c15a41c983923bfa17eca070f490bae50390b685cb120c82d907283830bf445081c1060a0baa171c2e311420b947f64be585c63fa2504c2e31fcd120e2418a0885ff41dc17f4b7782162dda324c64919311f6e3ed8c948feb1fd464a435186a2325a3f9c7f3192921164228c9c8bdf043c2f74be196ca1e825eec26914712aee38281730df22aea5edc6e5067e03ec0f68864924f15042188959192911761f6845d124d29760868a508f9f327c34b87ce900b201464b494f929e326a458c8b1193522be2a088ae85a32d2416848778dc621da52ccc3d168e309241dca9110750ee62b383b90ffd27a65538a588c5f17a452e456d8ada11541ce862e8b7327a464c446b84e2042c23585b8837f06fc64d46218a4618821f1c56708ce0ee41f14829952220a2141c3a7050519e63ba867897a30d944d3837495df114c2a083bd097d0e363d9838c92b32bfc3ec8aee8aa3114c4ac445188a215444c988148e631cc464d4bcf98b630b25dcc9dd17be28aa5d7cc4118512e5662f8c28972715e42bd8172971723fc6124911878e24425c4c06708512e1e152819d192d2e0e83a82fe9703019c01b4b7d86820cdc6544b7b969a30f46164b77821a05ca5bacb57133d0b5664d8361035a0b525b9c5730aea05ca3e5c7cb0f9a15cc0b94b7182161c825b6c6ef0f452ce659c8b3d19512d8e15082c909ee236476d406d80da3262034c06900d60aaa5b0d05f16ab2824838848296a7215c64a42cf859e326a5a7c07500f60aaa03bc07100ee0aaa5a1c9a712f9241e484890702e92d064e58c94967f2ca45744b3da00a113480345ef8bde2cee4e9872c9673401c8028449166f1b0464e4b35a00a348c803444d94da113464e476b8ed60bf2599ca9708ae327a596c54f21822abe85690b08ff332640f68aae8fef1fe43fb84f8964f3254594870c964722fc5ad8bc8963b2ca458ccaff15e92c5e5f48bd29623325c1098cc104212b365508ae88fcf1f9c71581291ca5092e5fe824a91ef1f7c3c988f715992c3e0ee81e102e52c2e06c817696130a9c03982ac960f326c79486eb15fb3ccc7a44af982161f0a320c641137519463288c9895cb2ca464a4a518fce294256fc04715bb08f410a4ad595e63544574455585b61552569c45f15a31a2433b4acf81f62752550ca9d154205d2566caa10f661c421bfc69707460dfa564c7f1157d1b0e7a786c31e523cca563ca9313812b1622b86ab0ab52b0e1988cdb06512b064198ba0957f2a7c5928ae8957b327414a8d1708592aee1d984550ffd2ae662d85e0956f2a4c4e048078af2201a475c8eb118e05e255aca9315672bfc57545df91f20a5a257d0cd219e177c2574259992e0d0c38e425784ae09646544a5d8bce05dc5dc8a5c9563281c85a4aaf8c7a071a556c39f02ed2a26688848c950f327c1d18a7c950b2c1457d848c950312f468b84ba94fb327c2488ccb091529ee1d1817693e706b416548cd93e6233253ac9a70d7d29ce5828aea94e3261c3ce881094df23fc6208c2e94cb242c62e8c2e94c3000c26b817694bf06541534a5d800605e252dc9f30e5929665a9884094af064452ac34d054d294e3f28a5196062baa525c1950b4529262258ca8948f03840728ca8948b2c1457d8488948705d41b189f30e5929061b28736947f00fc01a871a833f067c38d4a3d993a1b04807415f946604f40af4a3b93ba2f7c519888902bf057c0bc4a3998ba308a48dc6e501f6246a51bc45301f615044ad45ed909e17b251acc950df635243854a2996062bb2511c2a701220aaa3a3c0dd02ed1af6061874680db01b435e8c9c94431f6c40a4a1f8742168250ecc97033a285602283cb83c2082a14bcc5d07950a4e14b82930b45) (ReplayFast.packedGroup 6 0x80414387651b9710fc7ed4a6f96ae316c5374dc98ec61d926e3c9cd14b5371607d87f5167e32526e1c267180917d62fa8c24971731045c54dc190da155a6dfc0050bd9313e6278c2c9b7b099c5eec25b17ba326a393cc5d0e4d1c8e0ca87228bd717ac64b411d86c2326a08cc11d023136ee1ab833706612ace2348ab2823304640a04db984d2242c19e832a9b6f2bfc4084db58c22262a6d9c753161a27745154db1821a22e2468c3e50dee23426d4c8d702ee135e82a84d720ad2cc61358b62936b3fc464e8fe51ff226d238acb310e29046608c811f1b51050649b814094c3415482b88d714c2153208ec117023a36a2203c795080d36be4ee855c8bc31ad435585e082b3056418c457b832215ea6a1c11f023a17b43878d43126d36b679f8d4b1e8136ae5928af49b5320cc5d184a713d6369e44c817896c7064439145f998ca092a2fbc899094d17d60ce8b628bd72a4c2f58c9d163a32522f5c5f50bee17e42f5868f1931369640b8d898ea6082a699cd8902f1208e0ce8d751b162324699882317422e8c0da81ff0e460e445bb4da384021d926d0c0270415367e0c989f89b0f2ecc5db8caa8e4f361c0ba4319993a0c646a187269b3b0ce41ab83309b371d74144432d86ae0cb2497c49b205524b6497892d173123461ea846311a1323685e90c1191934f60da84a68ee31dc42314c738fb22c94578495995162c944ac4b638d3630f42d149b38f3a363410547099a7a1c245b141c198e61c2469e81c08a6314c44d949c79a7a1c244e3476598e61d92325c7091a7a192a3c6cc730f191256639849483731c240dc42018e1234f410047578e1234f43ab46298e1234f431446658e121992326c7091a7a1932505c7091a7a282a164c7091a7a0b22094c709025113de69e84f6895334f438484a88ef734f43bd400b9a7a002c7898f2687ab14c41ea44638a62118a6cccc732049365e69e8f109b2b34f478745b398e6409a2d3c0b701322dc201cc5a70b6600e26c9c69b0d0e30922d9c5b3109536461a4823b0421363e1478bd49b1b2c343a988109b17067434385ac9b1332744f588451a860c6225ac4b50e25361e27c8d8591362e626c1cc9d165e1d743954d8193ea2e8a6bfc1930e4535d60ce86870b450a8e3f2897c850f34f46398709050e1d946a782a2931714c43b9898a9ae713d47944d6f992e065c58880af055935b67a58f150ea935ae6b28ca29ad3115c63b4d6786e2327a6b2cc3d0152327a3e3ca930f8d358e5948aec9ac30bc46544d5f8d3e1ab462647598eb20a2a6adcb570e0535660ca8ca4891f2a5c549848e9aab2f7c5a68bca9aa7037405c8176834b152c14e418b834a062c3914baf95262eba6a8c19d1949353e7f78b351fe114c6298911d18ce447a298c53119351b0e79c86c284932d5c6154245849209140de4d4d902a34fc40c4d4b85f20bd40bb4d4783b632626a0c1930ff534f678282691e0d27f664d8f2b1e6e27f269dc5550de933fe3558cfe9a731b8c6164d3795624312435c371091507960f2886a9a5317646944d358ec634c63b0866e812b030c22c80949a5b0d143104d2b8ece1daa694c55502ee029c1574d27897e335c2604afd9e2a13d478e8afc9a4b1a1c1564d1d833a3472691c56b0d0e231268ec34d137d2b662928ad89a37066438d4189832a062268ccc9d0c7a0fc421442a18e12325472989cb0541342e5f48c970ea2067419e81d51a150a6614c87098e123252648cf1f1e66324268bc1c30de534465048ffc918b18544624d0f833a3162686c0ab054d342e50185549a1305cc06184b699ff15ac36f8469119133ee18382ef13890a6614c81291396395267cc6970c2a067465986f90b5133de3da8aca99e72ddc2a08cb88e3322fc38c4cef973e35ac5d04ced867a099c2174ad9993e0e944ed43cb992e01041e5493f89ae2b6449f4ce7809e01345184ce58fc60a22572c7f516062bd45724ce185163d247ae4cdf88aa05ca66ecb55216112e625b8d2509710dde19e837699a7334c6114cdb8c1e2d5266cc25b13fd31d60378176836306c43a4428b98ea0a2a0e0cc75038119be63a866e853731d414d478398ea1e0a0fecc7503f90a1e63a8286840331d410042a398ea0a8a66ac697033a168469685a286eb27fc1ba8bdc99a735746164cd19862250a58ec7d9163933363ec8b0315e924fe49f817699970eac1c84cc98a4a327a662cb5719872ff45e94cc18df2184c30440898112021c1084cbf86c20ca2470c491091a0e7c4704c7f960614b463f8aea8d031a043944a9788b62a5c64f4cbb80ba019425b406f898201bc25b4cb98a2a114c2874cb780ce248a432c33d10c932d662e889b10b519067ff864086f72a4c1bd4cb3833a0cf445c80a1054d32c654f8c22995f1f5c4c3897c8dd31ba482048cf9e9a1b0c37588ce995b0cb424e8a40994f1a1c353846904ce19da652c697054d328e34d8c3f054d32865f48b6916ba168a649ca93193d324627a8f48991f1a0c3944c8da1a643542a790ad0eed31c686690cf177631c2645d005200e06ec47e4c89800a05e2643c2db0559321619e8b0899070b7c16c8ca8920b2bec3794903920624140ba4c81a00a15c48034c7f8fc6071263ecb090dda05da63dcbe9179531e647c896698ef30246114bff8d361a146154867969a2ffa430c86110ce)))) (q (q (ReplayFast.packedGroup 6 0x84a381cbf71be51a4e64b8625104517d63bc8ddd17a516be7b0829a8a37325c12b882f1b51137626e893e8a0b1b2428d89b28a0715942ce8d8a884b0674692442380de010c58542df9df23652166cbcd1aee2f2214fc2291a1108765ae85af0f4a1a6c2d04121969a1e02075c67d0ced038e5bb832a81c3325c32480e1069a0a7c5ab80e301d61c0c5c58c9b033a225c5e48b171a8e23041478c9904220f34110821d1072364c0908d01054a0b3405580c90f8a3252090c2cb054e325406480ab0f8904768078d9881d7038421280fb053e2d5c64b834d17ba32640ea8acf023a0cca071c29f16ae32843818c9b01c2327464c8dff0ab215043248de313ca191c3198c97033a2f2446088bf1a8e2e2c1a68bd317d2377c56f85bf04223644110821d01c6108c45e850304ba349c68e80eb1aa61f4416f869281c72e2c3818c9b193a331c02780e315f632742a0819d069a14242828e0318d1038e10e822115f615043238e03008232742a0819d19360d3461288390bea364c63485a109d6119c39485e510de347407580e30aae04846a98e068d27168426786929c0f11042b04e0384d20f3468e872d139a1f440ff8a3118c60e1a634c8391b2631a42aa817701460a926ffc9051929377e64b834d033a082a1bac7f5156d04761ba811c9b8731741e385fe9943038414f842501f62d5c5ee8c97069a19245e48d4706660f145f4819d0422088464c4425920a325214fc425192e03846e18649112e06743438ca1051e0d340be8b57192e32846a38df3162e0a7c5b947f7840a20ca27dc65f09ed109664b8649084a351c6ef4425993a370c07086491bfe108c2128c97033a0d343fb8afb1c06142c5ab8469192e378c0ce868719320d345e98df317d22dcc2df8a030b4209b404e85590e9a13ec15382b11936032464a88f312a6319c5e887329c0b09ac13681728fef325c02083f304162fa457d87f717a537fe64e8c9701c20d343248afb033a1a1c64c8cc71bfe380c702826d013a15641538dd1193538163438b7316ae37ca701c6f319293806035807b150137fe4048c951bf72bec3794dc39bf6038464b8dc303aa32626e1cdc3120a32526fec04f009a28aa6fdc6e315f61bcc64a4257a0aa415c6d484db09a6095a1ecc43707b1376e6ed90ce99d30aa467482aa9bf3325c5bb8df78322262a6fac4f71e3d32865e48ca1179937ce3bc8bd317d2168a167c2cf019f033c2aa4df184b61d426f7c4f70ea937b62298deb86e218026ead005200e1bbc53f8caa9b5f415482b88d7127d350e3d48d429b1b1bdc2314375992e075419e864919c62d5c1ba8221033a08445f48bd29a6b34d43b24d6d8d56232220ec41d1fb52b6e7f28ff881c71a6c62082ad0b42038c641493f95b624fa62bd00f1b3240d250ecc970c4a10741054445a00a111480349b5936a366250acc3d1b5d26764ff82691339262e64b833d03aa2c42475cdad000a23aa335cf1f0cd520ee64b833d1439208e50a8c968e8f0114105466b9e522c1c7998d6c8c03130425e83ad0c0114367ae828a89f71304037874681fb38fc64a8e5313961d5a070c0e115fe03f2210cb830f4e2ac48628321a1ae1db44c540fd8de63252075c2ad17ee20b2070c82318ae03ac2108649192e377c4608de301c209a4130866b193635d45f48bd309f2101c64a40e18c9203845f483c481c3192464b8ddf193218cc66388c11a8e378c34386c9033a2c8c3f280fd0a0a13ec284850d1aea36442d08b5d0cba15d40708dd503fe1cb40ba817d0f2a2dcc01b8d8d06a220ec1904dd5870e2c7464a4421993a2c7464a40eb81d6315c4118b570c922f241e28be91bc6142418f8dea81d7327458e8c9481c3108426080eb01c1315e411850d192e192419e86e316ae2f745e48bd31a8e2fa40ce83330422088464c482395fe325c3248dd510462d5c6f787e517161c0c64d8c990ef22f245e98d4717d22f645f1819d18ae325c285886498af37ac1348d01184a17fc6c98c3318ae0cf46f64def90462d5c64b8649067a2f745e48bd31a8e2fa40ce89ff0422088464c4ded854a02ac6d28943192937ae64b8d471932150419e8c97033a364466386470c662d5c3818c9b0422280c110821d105a0b7c2aa83ad1bd62c7464a4deb870e036c22086930b41323e64b823d007a0832349c693195113b62768943186630b263ac25b0d1a0b7c3a8490787660e4241dc8c10b7e280c483883b0e5a31a40ff8c7481c30384654432199361aac66384690a8216fc5018211191e088410e8321117903ae34e80eb0981241e4608907051e101c64a4de3968a1de2647cc8f044e212c64a8177163a31a2647c55718d22c7464a49b3869e323a411c8230fca378c64b8649067a099c5ab8bc917a625c45f48687033a26cc153820b015636326f4cb770669208e6f18c970c92208a464cb731191208e19e82670656042c086850b16ae11a45b988231bcf2fa45e94de58d0e06743128b730b451936326866e9bc7325c0ea8c989bc318946ba4ddf97922f342a48b451bbb2fa46ba4ddb8bce17a40bb4dd98e9628b26ebcb4517fa1de26eacc9d163a3252497d0372092303c497905e9ba71fc45948dcc86970d2c38e489796b227da440c881112e1c6213bc2771a8137466208c788fef1fdc5754dcf9b921d9a525c6871495373657d8af48403) (q (ReplayFast.packedGroup 6 0x6223cfc90b172919060f686e50c11091e123817688433f8c3208fff1b2a1e1c82685b30f3e10820d0ca8f1571024e04982a4831f063c0d08b5a831b063465548e7836a071a179c2f705e605da3b2c8e713220b7a3b1ca83195510d6214843514da28ca136c26d0e99034e3b187648197032c069829480d3028c0344e3781aa155271ac6a319511fde5d38ba90fed38ce35181a48e1b01b43864dd39ba6326a347c61b0d1d239e33c88e718cd38c6717855697672ecc8664e2f80c210f455e450f8a82143a716ca6d086922be53588ae9b1f2f7c5a28d8e93ef2d7c4fb4e2b985235f46124d579e920a6a644c95d1912352a5cfcba31aae2e7a1d4cc9b18ca0ea2538c74b10a2204a3f0c7e114e138a642b813888eb11d464d4e278f6a1cca5d0cc95134e05025a5cb4b11362e82707cc9d193623cc7074e25921631741244e238036006400e88d49c43404c2d94039952600e209bc137192903f671f8c951ca603f44e58e1f9a621bac62140398bd600e23abcc430eae1bac6984e1d84722c4270dca2717a508163ad82051469385e64b86151bab325c19e8e16800f37540038b38825704ac5154b6996d228aa70cc3ed120d385e0ce82109c2b322c0c08c8090471b8c19e882296eb31745ba4c27993a3fc421f821c90b7242c61343b587da0ed202dc34d00b516b65d0885b111605e215ec615033a1a5c2d64291857a0a42151c9870545384e3f88d768c0b144c3024137965e04da708c7db06a23532707cb29134e20fc70644e78fe2139a706cc9d06be21143ad83669c17417c17f4e0996ee0f0a66cc36119b1381e49782fe9c07260c40a4b3383c62cca6ffcbe51ff92c7e58f8c8082cb05943864843908621040ba4cb3987a32ca2bdc1df0af50f5e344845707ad36067f88c9d1fca19cc7fc8fdb087e04724e9c9d314b50ba662d8d80851b0a341744df796ee21922aec7950ab92c1e583850c94e32c343a28a709bbf04a432f4ddba02636524e4c1d513910aae34480a90555366e4798cae9ac307546c54669a166430486c876d07ca0af41488d8d0cd20fa48694d439fb619ca67dc457037a12f2659cb4714c926ce78a8f1d0d8a26ca634d04f20c519ce339811d18d21b043b1cff10ec5118e869846298873c543148d311ae6282a598ccfb05da2712239cf3f1e820bec6b040e3867a1b8c59880e2876b11cc1da48e1993e14944704b5b802e004c62148819a8632523eac015001a32ca396c1110e591e8e5ad88fb11011e363ea8d9a8f0715a413187a285c71e0c17141fd83fa0b8a3c2c7830f090f560fe8784857b0f5415e428d87aa0a322d9c5b30f19365e2d9903a9b2b16cc81c41c98392365a14dcf630535319e77d8d948d6b319c35a8c9a9adb09846b64cf387ba33ca0acc159193936463f1828894bb05ec1c48a5c8bbf041c2ef4a15942a327a6a9ca93163933fe6c88c9697b7098467f40e18aca03822f7c1070bdd0dfe010801d06fd1b262b181d90c2a24d233fc25b17b509de2ba82768cd71b2433f45058c4e141222ec56708b90ee622a83b88c7318e4335492f925e183a3b0c07b1aa519be3b0866e8753226c1d44d8784da02741534a759b0e433a1d4cc9b0f6a29d21c8c3a90721360e44d85f890cb075443241d783ae074c0b94a0b941619ba677cddb21992ece5d990ce88432db48318420992323cc4be48f59bee325a325cf490eb118e631c8c908517192c1454039807233bc64a47359936226c47a873499b30cf466c4cef964a2bfc3ec8af493db32744fa8d82826f32543da8c65126e1c4c09b883319de2e8c44c89ed0bd937761b28d8a9ba71aac6e047df8fbe1f8c0ba4dab825e05d26cccb2115a9362e19e8267066135de5928dcc9a8301ac15248cb8d0e232a692cb731ae9342627b86c48ec31d5c27a876095e72bec5794d01987230b2297cb250a5d23463b6866911a133ae57f87d91b5532f63b6846289cb139417f4ca7842232f438d4ca186a221ca0e5c1cb1b29307e60f8d9498d340446cc4b8b838a2e2a31cc6391e912fde64c8edd11b20a1a211c4230981266e5f1899b13bd1bde5a6877888c70f9433483d50dee0af423182908b5716ac67585a48cff188c33f851d06aa1ca25eec1d31a81230e461828e976320fc4568178910f221c5c24b359a92073a58fc183191527ae4a18d4c8c731bac79545e7a19a433c24c85e90bce18e2447c99310f505664f5815917451ee64478b768e1338fc7648c97192a394c4e587088a632eac4f58ba284ef074c13b432196aa0bac86285310f7242c4856854f06410d2e11d834a96170bac86241e991562c7c0f44adf8eb628d251ecbb1128518be5dd862e8e07326476e88d90c5113ee7648c9719323b7446c84fa8beb366459a8a3c81c31b8c653403981c200e464c8643193a374c64a421d9ff2047201cc039192e075464c403981c208742fa864900722d745e44039992e326c12d833d0d6219245e48b4d033a00e45f48bcc8beb087464d8c971a8e0cf42fa825b13fe0d8464c45f5920a325210ecc970c920384381819d043a2d5c2fa421d8c922d742b28b17043926ce33584f51e9124fe62688728e0719245a687788beb17d438148978fa221ca437cafb15d5136e5948955140d134e82a905709a6136c654482f88a606f4260415982c20562411c2670afe15f40714781808e) (ReplayFast.packedGroup 6 0x33aa608c90b182112a60088e6485930b2425441bb837632726bbca8b1aed31b60818c6c92af3a4464f417182e2255a5a4ce41193121065a4884096272d2473c41a39626068a0c7c00f031d1a3e1ef868e9b8f38bc64e46698cd232326cdc9a71b3532265468dc694df2a3c537447188e209f40798096930b2aa44c24a4d9cb6325a0c4c56f031127de2188a4c914b0fcc452496192c232224cdca9913ed15f661d899a876b15f41da472d820e1cb2762c0a715113b0e00e8019048d26f664c81d513792cee460828f117e070c59d4ec1993e0e7c2638bf09d7f14242858c9710ca3262207cb2b17f6103a701c8531c0521d65fa88749b4b20541a88da49d7b2fa44024ebb95ee1ada75cc7d1194d3ade34d8c3f1aca295a16bcbfd1b1d033e06782d69d6b1abc3508c4c9d670dc469340b38b5202cc108488d920622343c988211a9900ce21980330851018e028806319d131f60ce833d1b7a31f2758cc5d0c9d1aa60ce86250d511f4e3e98c96841f0d041074297878e0a5a1ccc399193d3abe5a38bce981f066c15642ff981e0bfa668cc3719a131166228c4919553ab621481c7018202045bb4eab81820e1a754c307070d27ce64d836113e50e1e64e8387198e10ca65ec697073a32f26dad0d3221636d2599c6e516653a9e2b5887e9b571be443f4bef8c322fba0a6c14d1b55315628b85111899174e28b85110ba5285e1d185aa828b28641af8a1702890b6e16d82390e3d1eae0ce869718aa354215ec56302ee16741d182bc8e1732542f681790f561c2a059ca0301653a9664f83a50f9d0e661cc84889d470fc464e4ea182ea181c3a2815b0bda204a74fc06106dd239e03688e69d3b158c2e9838e8d9b1b343944e318ac61b941f88e309d37029c154489186be37644484e99814e0a9269fcd3f145d00be3e88177005e0dba636c28f18d93a5e45c86a493db32745fe89ec9d2b0e742d2415d82c205745194e9382f215c46ec4e13993207b431e836114912f365458e12949314041198061149100c61198031038d082664b834d033a016c67a820894f329e45e6422d99ea08b2748c0a713af132c24645bb84d2242c47f85bb19351e7e54f879f1af2275a747cc3d1cb13a366048a9317e13a2e51c8c9a90b7317442d4e89993a15041114e87860e2cc4742c0a719d13a0e64d88ab11e611d2740c69b0d1230aa73fc25b067a176273ecc9d08621634663838690331ce440c881301562c5424447fb84b6079c0ca87fa98170cfc3448267181539ee1338689144539e64e78a5a930b243c4c249479606251a73bc8f918ba30aa305c7770c1512a6254850c8dff226c37f4e75874e2fc2739c0ab0911391e5498c9f0746391a29ac0430a69398e0508a88955b029c7318ce88cab2c1464f83711512124432a8aac990711046414e71836a06fa737c4c7075a2592521c34d1815283e50788bf11820e223a7c36302ea0e243a746ff953e290a0c6c8ab0319109e2a3863d03b239bc6f58371084e2a0437f80c30e0923863fe88e09cb7076472d4e6f847239ba60cc389183139be0d382329cdb027c0b949a993520db22a3cc9903b218f4720434986920ab2034c34d0aaa01a40cb8546997b06742da4c8da17a42cc8608c8d21b232f26cfcbdf145529e66bd8bca94ef325c30a8d9e82c3055c0b08b9c83e729e453b81f29cd70d441a18810969f029c5a784929cd3075464c43219b2a4134831878f17060c0c81a904920be0c8229fc3430a7d399e0b983811ccb28045c040df891a037c0734447993207542234a89993e2a242454e63993e01ec5448e608ecb1dd464c8edd1dca1d92467cf1d13fa3ce4467472b993a2c844fa872a9cc301ec039848a9cbf075464b4e5d992e18540ce87d103b2329a72dc615100918e65f4821080df0ef403744a985321dd477282df1e3e12a431c828a86970d2c64b4e5995263092458cc9b134e22c23fbcc9510661fdc3ad86fa94173cac5054a7594ea4332653cca7192d395e04e88fc8bcb1be42f2495792ae1efa728cc9d085634841c3484193e22102727c3891849093e0508720848f3bbc7788c99049e091a5c3c9870d2e029c1a88b869473242c51c4e4d992e0d440ce820a89d7242c611448789162a5c2458487160613ac5754e4b952e114c3794e49953e17ea297cb03153e14ba658cc5b1961391e60484c714f939161b88a7c9c8709a44ea405b80b6325a4bdcc97069a25ea720c23d00c2140268dcc9706e21ff468d41a3931e30dc0d148e38c46238a71ec6d10dba32a26b9c45f18ed13de5f486151989063635b818c85170a643ba8ee505be197c27b89b31e2a18a41458d730eb138c630a8634992317bc0ba4a79915629e40f94a558fe23242222c86d088a38c23b1ca7f0ec523f60ce8a5488e711cc22082f0889f113c47e4e3b84c2326a066c42d019a10a2526c1ff149a10a2473c36511cd38665fa8bd49923269c648420f8d2a083a233c4671c3138e629c8432888b10dc2224cb3952632ca6c0c4950f1d2cc621b843d166129260d38176888f313411942fb8aaa111c64142f19e7e3d0417d8dad05e2111c5244b9586e638ca44fc357113d2cc61798b30888b0eb421941bb823a360422281bb1b5a34c24e9cb4913a52d6e036870e957323fc1bd4a8391fe310471540698aaa01a40bb418984ba06222f2c1730bca))) (q (q (ReplayFast.packedGroup 6 0x241e6a88c9683631a1422b81b08b5b184c31e860882bb2ef40b38c9f064e0c743f9857d1782059c4838c99063a325c40f8c99063a0c8c64b81930e862d5c4c387f3029e03ec6a6879317ba326c60889a71afe06d43cc8bbd11fe2c0c45685ad14e218940bc815d13ce2e725e0cb030a6614b42a2828f16ae38625dec987029e059c64f8327063a2fa45ec8be30b5a1512483ce59193d16b607d8c9702ce327c19187f306161ee45818b771026064c6c44545930e23fc3f98a2914a22cac58d8c0915522a9c608828f193632bc5ab89a3082e1adc5ff8c2b03631aac33b414f992e053c0b38c9f06460c741858bbd16ae3c5c0a7884f10a2059c64f8323063a1fcc47f8987193206c43a085ad16ee0e7447f8545120d2ef66a88697033a1d44149c0a70d2e2fa45ef80b307460a4a2d6cd7f17ba06d464d89a716862ef42d6474191fe28a4581882b1c0632ba2a2c46f18ed06c678b814f17d221544298167193e0c9c191831d06162f645ef854511fe06c44bb8bbd17821adc595874083630c8c18e87f3195e366c4158c9b145206c422e8b7697832f045ff8c2f185630241ae4f1b993208f474f45459aa21a5c0ce80a71406151278bc167193e3c5c1ce8455120d3c5e0b38c9f063a326440f814f06460c2c35a8be918b620140ce8a0304160dc4013817300ca01745404e598f722dda40fcbdd103d053e64b814f19320c9c43f8a789b7f327c34b819d014e3984158414f829e32644bc89771b7e325c427885510a2059c64f8323063a1ee45bb8bdd032635fc72c8c9b036a31745ab85ad0e6e2fec5fa857d115522c61d286b88f730e74233414f993222fc4b88979118225dc6df80fb192e059c64f8323063a1fcc1858d51033a02ac0a782130ea62c0c408414f86160c746a880a701561f4400285ed029e0c743f987b91161053e2a084530ffa0eb469384bf0982032435a814e8f730f043d88bdd0f713c4664f845310e136fe64b83270fe636fa701c8c1117e0e243794dbf960614cc296828f193221fc53c416782ce32525c5c23910e5059e1938dbf06ea042c0868b8b02cd0e461cb83909b7f380c6df4f0f930e304454c8dd09cb31d0c64c4e03930e326c3f98b43118222fc4f78dd09b7f0c7418581670d0e325c0ce82a70156326c1938f0f0fe62bfc7018a9312163c5c57a8c9d16562c6c5ab8967187230cc6558c9910fe21d26c9c7d11ba921e664d895d10f1288619187f3144236944b88be91e212f3e6df8176971711a46b64927924e111256ec39719951c060258adc8bd72d5c5e741679e1e0c9c19187f30616325478b8c9d0bd625e44b78c9702ce21fc64c416796ae2bfc5498af51656325c0ce8bc91796059c5f48be304161d4c27687388bd71fcc7878c95064e0c8c18e830b16ae2bfc5498af50e022c6c5958c97033a39646c98c3918660a9c0558e03195621d430a86090bd5208619187f3144236944b8861517951c063f08b8b0e0220846254f19961202ca73ec3b31cf93c5e5498aff09cd3c4e0548d5915753c4630a8a78846f268c11b4f0f81f61fcc55b4f0d8c922ff455e4f0b993e1a144b449d7993e02944eb425982ee1f44023825891c3238438e4747992e186c37c819d0e8d3c264aa8aec97df14a45f74ad999321ff41194017832a005c702868716112b5e56c8c9e828f051c2588ad702f1130e22b837109850c6e5b9817306363c1e1cd890686bb1a9c1ae41438e6e050c35f45cd8b9a42f2699cc97067a1f4a644c69b0d2e1a1c64f8a931c552d665ac8c8883ef327441f88ad03ee34ca782cc9b1c1e269c4564233993208cc66382349333099c4cc4b4392162d0a719c67b0ced1ca636b8e32868f0d1c394453197fa14c213fca3504fd3c0e5948ccc9e03327c28c89e095e72a2c579427b84f635fa589caa1162521ae511886a9dff02a473d4efd88ae30922a2c545142d29ae53583669df705cc37c8d7e9df331746154ef790ca326a10ac239033208522dac39d0b693bd61ce8e608d7b1af40b94ef38d36196c61548b7993a29ac45b4ef19a8e19245a443c394020f0a777cb571ddb2ff45e44eeb993e114c4ab4ee9820e040c4d7cb5717fa26ba33ac2690ce9357662d8bcf1aba308a773c1b50ff13b8e5aa849b20bd3b8654f8b2116061f8c57a46758cea308a76fc26911fe393a76dcb4d0c613b662b28a1782ee167450b4ed7822a046c2444e3b8ea6106c5184c4990c229d25a9cb5301cd1c5e5868c4917da263c38b4dd39c76374a76acb65038a1d746364ed38d620a7a768c0d501ba1682767cc9d075a0e1c06c8d27097e326c06489a707153b365948a068db318542a2429d8db20a72765c7931a9934fe69f8a329cbb07fc4fa8d2690730e2441c429d8a860a725e3cc9f192e2f1c13488ff1c9d2f1e5e38c9f08a6116c5294e4f869a23ba5e3cc99192e351c30a8e9b193e39741b88bc71786230445f8e4f12d229f458283a71bfa016a71ac69d1c69393e34d86851c9d3a8e35586009cbb326400c801d1cb93a6e64b81990472329a748c05902e53a261e085fa8e5b07fc5af872c9cf33a8c74449bf84b60cfc4df4e658d2e3a6a6b3c01f003230245498d671501231e27a88c71935396e34382670ea139060e48a0d1d9111162228c9c805f00bc64b4e2f8982349c35a84eb19350b3e1678c9a9493292464c4ceb9516) (ReplayFast.packedGroup 6 0x2c4c0ba445b80da06d43fc4427994633440558d4c8843008c00f8c97032e1f444c543ef97d216fa1c5c98b047a325a191c69b161100c63248030829f0a3c0a74321851e0a2a18ec1b504650c4e5f48830861732747f88c8b0f150b4e48a8e4885972bb46b88aea85172f7c53c40d9964a2b32063c2cb05a601ac3e840c180da1bea044cc6113562fec38a408191b20a2a017cc950a5e00bc4b789790fe60204079810b192a244c58186d307122bb4672874501810206017897901120c8c18580810ad62dcc0138c9714f22fa40ce820a8183209c40940818112020408686f9192a03ec017890b193623fc489896f12f22d7419183130fe60c2c28584f30a0e13f40a7840f0a9229e464c864917ea2fa4756806d17c60a245818c97071206743e987530706204c05584ed10bd02fe0ce8a02810300bc48980890102297437c4081805e244c7298c950fce242c47f910b064225e40448323063a0c4c3f9830b14f20e2c52e8f150ef63cac64d84f50efe1dd40e48f211e6e3d345ae876515fa0a6c17185490c92053c7f88c9d21be41043f9885d217a03040408031105a36a416e8c8b0f1613d478a877503923c8479b8f4d0eca2bf414d8edd19323fc48358c971d9213ec46c87550eb22f947fe89bb0b662b1c64f902d11de38fc4e580be818310c40b9802d018e0304019858d1a4e03640bb855500ea1bd21c5cc991216326c47f8ae9036e2bb46048c9f160a1a5c4388d0a86430c4c18e802f121621b464c42b18336321a0a7cbfd1791016e6cd8c9a805f022419183130616016c64a802f12ee325c64c814f0472201427b8c9d046606d404081a716ee326c190838a829f00bc0a788c1117e0ac2190c0010f5e0a3a158c38915c9053e02d802f118222fc086808902162dcc5ae831d062632742a0814f193a326464b810b01120c8c189830b047a21cc119803d01022ddc0168eaa829f0c8464e854119322dcc5ae814f193e356c2ff89ef0d6a155c1d6850b0a0e0ac4717432199360e2451c42b181b20e1a0a7cb5d107203162a08dec817f3c5414584f50c9a26ec4da832080fb32741ee8ea880bb1ad4502402f80b60434044810b16e6325437c8323063a0c4c185805d09fa141c28587f302fe01f40408eef193a2d742a48a79193219245f48805038e01b414483891472308c41686b5171e3804767802e80bb2ddc05f80c100ba29e475e8c9880bb2d74279850709fa0314777850b192e01740a7803d008621ca0a7c37101b2327c0bb8ab9033a322458440c59d1a38ba02ec4330c922f2202dc05b192900b6062802d02e5016e02d8c8901120c8c18e87f306162adc5818c9f1c960ac41f78b030a5a1fcc299828f156e327c24d902d139638fc3f387750392002c835808906460c4c18580ab00a2029c23e8c97183e06747918a1d14421df47ed884f0e8231c478a8e530e12233c4d987850536326450488d900ba34bc0a7405d9d92410486f8d5514f23b7402e90ad17d20a2c85e820b0842009c5b9910a87df241c4c387411932204c64b8753033a21cc1f7820a85632c0c29687f30a660a3c55b8c9f1c963224191830b10e2255c64b819d19321f4470b863914f1053e6d086f880b732240448b5d06460c743f9830b01ee03cc5b98ab71932327c64b8e2301520674158814f193e02a464b811b0a56016c4398e4b07dd053e4ed814f07462a5c2aa8e8a87df16243fe848a829f388c64b814f022a21cc11c89690b0e163c105414f993e0fec1b88e9b0b0e16245094065992e18940a7405d8b8216f42e185c5038e00ac42e806500ba12ea0a7c14f192d0c9e64f837115110a4e5078eee829f20143fe8371009621ca044c14f0a1602220cacb5f13e21e82044c0890fe62c0c64e83b71929022604487f3160614b4299828e8113325426c8743029e0c9c191831d06261fcc14983df1a421fec64f81950ff6327c0a7829307de0c74185859b103e325c18e87fb193e053c14983ef0b36116c1f7859b14ee046c04441959606294c2968e4b032a23fc4a38849130e366c6578c9b107a20ac64c8d911a9a204c1c483630156325c3a986151e36109c68d857d0f461ad45028487104215120cac31d029e0fbc26c802d06461fcc185892d160605fc6ac8195071217cc0558ce5104e3692496c17300a2241a410c179074e250240fc0a91ab1116e5ab88ff08b6115c611881f19311fee3f98ab685271fec64b8a7917c62f641938323063a0c2c2a28907033a1a5c14982ac8ff70dd464f44d98fe62c0c5764089992e03cc64f802d06460c7418583ef1576185477d8a770112045402384d88e872c0c3f98a511ae22bb20b3c38914a50576342835c829f32540a78c9d09421e340ae890b079a326c0008b770ff632620aec14f193a12840b38c9f06460c7418584530e86326464b815d16ee0e7466584f71b7e364a3c6c8c10f191d0e64c814f193a3b542508323063a20844bb828f192e00045bb8bdd032635fc40f8c9b0e8606d44d886bf0e6e2f144964821829e327476a84a102ce327c191831d0fe60c2c4f38b77192e2f7440f8c9b17fe20845a1492d93e224b24f3cc9d00020b5c7778cbd192d20864c38c97120e1d440ce829317fa2f523d8caa50f6105766bf8bdd103e39c20a7cc9702ba0c2c18e8167193e3544055819d11de1a5c3a8814f06462c0c1498b571041)) (q (ReplayFast.packedGroup 6 0xfc431e864083eb07d401d4d7b8fb22c0c5764c73960631ca6b8c273158910e664e84390a7a10ca6b3c3d31929319e4ff8db10821036e3e881f90746036c2d042998532319c76e84fe845b08b464c4d21992a04e43eb88570969091e69882471bdd344e6848ce10a1a342e27a8c7a99ef14643e74665992a394c4e5866499a30b7c4c88128803b150400e83ad0fcd332e58d8af715e9105e35b8417185533266f789910ea932ee0ea8cd8996308f411c80c49947327c229896889ab30f45498a64899f1f4426784d518991b9e373870c88970bec2258554990716bc54b42fb99060bea643c9b313f92bee4ee8afb146531ee7948dee80e3327c22989e110e201c40bb45a58b52344c2d24b9599363cac27a8f331aad04a60948c671dba377a507c6791bea2e54763477b8ef6283a0fec86b13661df42e081fc98df21ac4d9877d13fa07f23a1c4570e8526c64d88c9883732f040dc4c6da02a36525f7d0151b2d16ce80a85b297cb404c6cb478797ca1e1a546cbe51ffd2826504878685373d2c14d450d9e96143251bce411e41271e7208f228017390400541c983923c824d9c1c91e4521ae0e4800a8d8b271c3624755938e1d5233cc9c71e3d0a6614c86788eeb0a643ba4129825219e22d6c86b193d13b64d98c9e89070e6c787427f91e613b212cc1d504b1051e1ef85ac827f051c64f413b8276044c09f827f09050c6e1c0831a84931aac1244a218c2a31ea4d0ca9f1441243e1f88a36921309f448747c5952637422c1ca9f1341077e0ef85828dab191c36a474987b63c1a0aec45702b91bee5ab8a648aeb1f94514427b8aea09ea1a9c35317dd189e54f8d6683a7074c3a444b5896a3252203c06d06ca1bea1cdca9b080d0046008839a8a47148c313439f875a0e7a243c7af12121f1212ec25d090d19d65ae8674802f003c00b49d3820e31b20f3ca8d13a5063e0f3818e98c32c945508af490b72d1c42d4c27968e39da60fcaf715d930161c48f0297bb2c0c1c486f2941f1df450741fd8b5e07f2507ca0f03f92f060948774977b326c79584f50afd170664d8f290dd615fa10ac6250429134e5ab8a3884af11542e042558d361a1c616425384ae094c12a84d284931ad41244baf83a606b411a4bab966a07da1d8c33d0761282e5fe8de28e9306bc3a440eb8d3a03aa314c62914152dc658187e50595295e054868904d6295a525c5751495282e70f8a0a950f18546534a45993e131c5434a2f945e28b41d38a44911b079477d44c38046130a305c60b1b191bd664f84531d8111864468174816b026c05a846104e22dc2051c02100320cfc2aa80a304b61bd25cec7f11d9925fe64f84571c890d76234835c901b23cc4bf880c9737326c47989a7107d2e5646c8c988beb309c2fa811c958b1b845624b8f9b661c6a420caa710812d8e0548ca496bf327c2928ea4873333241cc4b4397ea200a58cc173008a399a487c01500261b8c6f4439b802a0e6c6f24407921e101a366cc6519ed061e5d38186897702dc25d46958d2a0d3c28b86cc96270f7c0f685ac95fb15dc3708afc8b07160c5b14ab9957235f45d74afd84ce1712572c6e518092b4662f83c7184528de3728a36928b251440b4acd9cfa3272563cbf517b22f524aec02f158d21361b88177109a1302170c95d05c2326a2e2c4570b892b1e3718864954b2c5428a8d62845b08b40e34a979fe232743c3878b1b962822261c01d075a130a54ac615033a0a9c0558da495230e840bb4a8b84ca098c2cd84a982e61c1402084a894ef110c6414217993a150410b4a6b876612fa3a6c8b90e99299e62f8e2694bb2d5c6de49a1952e2a4c4d08d2694432a5c54984bf0996327a507c8cf0b5d1c1e3728a930e0d163664c81d50b19281664e85410889053e0838103029d279e581852c93770e9c71d4091992e065c04882ac93670dc47628176864321bc54a8a91064126c62c6892c9343131c64f492d8d56115c6f548218b1a3262295c52b192d200e4c1898f19551e264108ef88c4f0d1436586270d01119664f846510051e1e3c387891a9e3ff23dfcb1b1d05197e64f8395125913fe14c865e82e329a4533817109fe1efa4c2c5970b32329a48cc35f1bb22462496c023003a391464f490795162c62477cee505bd217e64f81bd14f91c865a38cb0813f027c39045bd987e2d1c2de47a1993a008401187a0873f008c00e839e909b0eb463748498042008c00e86851db11b5636a8b949057128472a482184d2242c198481f973a35ec5cd457f9e6e3d3220ac7db14a235c4514402b993a0ef43538cbb0055087664e8fef0d820872016c4151fb500ae2bf87ed005a00ac214481b8a7a1314693480d934225f23fdc28f1aa91fce2c083d68fcf114c75947a18a8201f23b2c9791ddd193678a84f50c991d663ce881a8e871a2421083130ca91c564c38c110f262612384c98f13bd1b4e24d8c9e81033b7464c8c971d92020229acc99193a18f400c801d00c2384c29a8abc87b320cc5cf439f86e20e7c1ec45f38a9632a22e2c6a715a1170e04582ac846f25fc11b41bf8d6a06d416381be8b830ecc40645bd8d6a1aac615458d834e08e4119458799a228d22a4cbab175a05022a2c75b14d514ae025823d0e39024604880af042113ee4ec8d3e89db23dc14782a289b322645d68b451739121e0d6884c88fb) (ReplayFast.packedGroup 6 0xdc4c387e102de3644371812482df05bc47f85c6826704cc54188ff15321032092c07f006e3254288812480ff1f9403f4461917606b4446407f80fe23fc01b898712fa04bc45f8c2f19290ce664d8c5d03ed0cd642a8853082d01fe3f28335193601fc47f8037130e134c4be812f117e0e2219acc9d066a127403f88ff006e261c4be812f117e0ce41c484d2867301fc47f8987192a00dc1b0897d03de01b464b86fd025e13a445f8c9d066a327c19c830d037d0eae75a8cb0837f325c2be8b5711fe261c581836b081e20e443a8943018a32c40df433991fe13a40f788bf193a2d5c64f8875018f150401788ff130e0d8437e801d0afa2d5c2298ebf06d60e24207883912b627ac66680c50156118402c846b0002177c063433591fe00dc4c387e512fa04bc288816680ff01fc64a80370eba1444617407f91fe327403f8037054614440978c9709de059a03fc07f0dc61f945818aeb006e1444151812f071100160028896837f388c4398753102501fe64e8c9f00da0cd403f8335020604240b3407f88ae261c3ee802f02fa1e4c19c8c9b06c6280464a8c97075609ec03f81bf0f990eae0be8173001a22f44528b810f261d4c58188108673261c13986ab0a8200bc22b87cd0f9622f44ad892307050cd63f28c9d0eb2327c3dc803700da0a8c64b81d5025e0a3c27c8875007632542be840f154e1d3c666403b805e150422b82730d560d8436a8ebf196226c419a836f00760ce41a2863307561f2a3dcc03716060a8c288812f18c232523acc0370546144409781668e9f20d43df47199dca334236fccb70725171e45f897c846b289c11a440d851e25f2125cf2b081a326a0a8c9f517fa2e8c0a8824a8b730d840178334824b1f940db8aff104e1d640928d168a2323ec45f82a289df0fc436f8ea6806f25cc01b4235993e289428a83a51ce62042063cc9b02e6075c0d680c7046913a645f8e888957172c2e3822c89531f944bd447b9606318223ccdff1371067e7f1819e881b37d46d843eb9bea34221d5c0c319f50d8e2b987b886ab076c0ec8eee86970fc46d54319952637420cfca8d095105be4f78a8280e328fc038413395362a0a01bcc97006e1f9464a883d140d016e5fe8b22806f327c01b8c0908a6294a01bc05b162a00dc3f28a9f15ea20f464a4037993e016c0b78519162a145c279851109de13a40998c950ffa33d411c823d0fca261c0368825134e20f46668d751026326c55381250ea61f9c75a8175006e12f40bf80bd01861f441d5817282df016c58a87e515da20f464a4169955231741c483631b0904ce02d8b150fca0d94036813303aa0dbc3248b2316ae2f24097838915ea20f464a413380b6327c099834b0c2a2d5c28c806d06ca0fac64e81d906de19242dc81b509562c543f2898702d21f9428c84e9036a261c72e847908f632546e588190eba30bc3a9819f0e3105a62068b9902d205bc64a89a3104a20f466683191026304c1d78a1913bd0d2e64d89a7192904ce036836507d632743f2805b162a0edc64a405b993e1a5c3f289871b7e016c43887d080b701b41b281d506de19243f28b0300b604941a5805b130e1f941b281d500da0fac64e836f0c5a18ec11a81b50ea6049430a8873033e372c0998d4d1aea02ac1b18a13074e1c643a7434b96460e2457a883d192904ce64f813307f60d2c1aa81bc9b97209464a4dbf993e132c24680ab13ae35344128c94898f327c1d2868509210fae0ec83ea80b725dc0ea8c9f06ca261c036805b1dde2d5c64e8bc90c9208ac1b78f1b0ffa2fc449d8d1512d20e0a02dcb030fca07541b2806d098e1bf402d8c94898f185464f89871b7e132c2638259192a20944094dbf97e224ec1d188111cd6236c46e4db3805e3d522a9c6b50aa6155a636cb0317be2242617cb030712139a4bdca9f1385079664b817303ca25ea26acb4709a921a65498c2e90c3218424c886914e926e66ed89b918d936c67998da989ea33826d0cf151a25107e1d2841e9b2f17d46a14a11815228426cacc970c2a3a6a395cbfd0e55364e45f8bca9aeb261c7654083847a01840414cf78b823c544674759930e1d620a3c56b028d27c63ec8abe93d333dc64f493583da24d20cac9e90ad632745538195192e18546ba49c39606270a194c365134e0ca24f4cc9d13e227a26a7c6151ae9337e3428e3295e3116466f40b9960a145457840938172024a60dcbfb183528565868a149a3f325c30a8a029917325c0ec861b106124be820892e80df1a9c0374b3799162cda67ece2105f616ca270cc9f189a3154270848c8e830b7474244a99bb631b417dcd4f1ff10a5614a8d1f08550b9e3f88bf8817f325c19e80be801f36440078707193d003e0078c94856306f435082e6801f003c6c8831f005e0ac400780130ada179464c42b1849e2aea007cd91063e0c3436786db005e0fd40fa800f0d2e0ac403b84a90e820f3c55e844305f637c464b47418c7a3262254c0671931003e007800d0ada00bc3a08c990952325a3a0cd91093a00bc1fa87f119fa32645c08d930fe21d026c9c753160625126c8c02f1932219464b4d8d83c60cf419a424f81861164127449d992e127401786e510ca326224ec6e5192e078c6c6833d093936363728c9707e204340858dab1931157664f8a9b0ab90b9e17385e3070936261d68e509afb))))) (q (q (q (ReplayFast.packedGroup 6 0x29e2320c7d9145118b64d289ad1955138e316864089bf137c2718ca88f7b1d9c172479796da1e5a151c2a3192d02560048c95164a1fc45148009192e0ea443b8094875323fc72440959936325400488f30752002404a847a8f271a543c947738ee60a423dcc99111dd1eb6824812318ad06e6094899103711e8e3db87768f2f22a43cb47a196c21db485888f08d833fbc64e86c10f151e5e3d38b830d2a34dc3c9c29121ae1dca3bfcb6d17061df63d38d370eef1a5486b828d0ee71db430c42e5a0be0b923b8c77721a90bae17587ac8edf0bac863472b95621eb238acab1218d1c4e82790648e2341343cb46c5a09a419235ec86b0efd1ade435877c8017002c3be4695a2161dba33cd10b0ee518668858770884f02ac38842799ad6109a07fc0ff11c9080e2a3827881b7080c06d407f80fe326223dc7d908f5039e28080e685131f8c144425984b2325a14ec6af0539163e4588c9e8a8b151464e453b975e326223cca11193d112e50a8c9e804729dc225401d8046007212fc7a1193907d61fa81f4849f097c127427b85be1b12135c6190d29077e13581de84af0f6c12b41dd83ba09ea20fc479018d0b7e14c867885470e8c15141b983720b7a1b9cb4517ae2fd45e94237892a1e4210ec625083d05167ed821c825b22dc45141278e563272074cb031231039e118836f036a0d943984095930e274c01b812c80ff190c0ea8b4880373124431886080130dcc00d88ff0012327c2b58ab880131adc47f837300362ae403f8009192a025464b83430fca07b46978d95001e388c37c8c9d07962ca41db858f17ce25a2004cc9700fe0d0c47f86b71572006c3f2837316ba07b464d8e7718ba28e434d8c3b1ad22aa45538a451a5e365471188d506e225a40528a7d0a421464294859113f2329c1e58127047e08ec37c80b701ce14ec64a862701d232a4004823680ff1af464d8c9500361f9403f800f193a3c0c2508aa717fa051235ec6b706e62d7451c8aa70e2a325235bc3730ad6006a24ecb29140e327c1db8be711b508de47f8ab9178e2d5c11b849c8c032a4c58e43738c020dcc0178865192d180600d8373001e32741e78c948a7732744d488ff178e2d5c712880d158e0dac61d86b70a762bdc576437386e6326c64a8715154e294a1b9cc97003618546be8c9d17fa326c62e88ff1e0a32520a2c9d316ae261c64e8aa915c60e2414783670f4605145ea429d86e60a7224ec8ff051e171c5638416890708cc294852118990ede5828519076d08767f1821c853f1ac464e8e79077a1504033829e888f325c1a18c9f08ae1a1452288dc86331b8c124430d96362bdc576422da08208b217dc23d099e18020dbc4310a8206da151c5910b123ae2124c54107ba32e2116c7bd037e41320f4d0410f2e1e3c826849b2056067a0dfcbe505f62fba0c2cf29193626d43ab8b4082cf07a464e40f5992e07541a1822c818f3fbc64e8dff0905006e00d8c96813f02f42658a808077063c785401b83aa031c00d809f06c21e4c0b384530e26150407a898711fe20846f586bd06e21f9c12486a10d5e0ecc5ab8c3b186a32543eb8caf016a26ac4d18bc90c922fd401d89eb0d6e019c49d818502e6145c0d68446818f006c04f83610f26059c22987130a8223fc45f88c1104237ac5ab8838807719245fa8bfb0a020c644f5401b8e26027c00d8b5704f1006e04f87130f26006c0b38b5700c2230445f87e5071221d406386e30075031e2698c95037e0c3406341678f261c4c04f88ff03aa1f941b081670546325411b89ab16ae09e42be83d31792171c3dc4279969219245e44167917e23040b340f58f261c4c04f88ff03aa12745ab80f503aa127446088bf04f1127647f809f0e2632543eb836103aa1e4c24e8caf068608dc4d58b570afa0f4c5e485c71c461ee65fa89b1082d127664a88bf11822f7207acbc90c9203d45a4849d06c2208224ec51908a6031435e86b50bfe236a13ccb570f2614642298713013e23fc1c48839196203d455c8e2b0d363c4424e88db198e0d8452440f5914a0d8c13b827901e91e4e47f809f193e1e4c4ae8ab881070c1c04181768f430eb43d04793992a327c54987f110dd1c4e64e8ee917fa2c8c64e8c2f19290c6662a893a813f325c389879300fe326c62e8319193e2d5c47f8bff192a269c65788c1117e24045cd87d70712103c38a896310ea05e4001894714e6229404f8ca28f27326c64a8715154e294a0b2c8bd1d21027e01788ff193631746b48a3914ca0d8c0c78c3b0cf605cc0b280c9013d059674181650e1d1d66324863917a51d3e6048efc8e2723fc64e8eef12ee24045fe8e0f192917d67f28ff90be91bf63608da2893b325c1a18c9f08a6146446d8e230d7a325c0d382391d36127411846bd803a05da307cc9f192e013447044d19d46134426745df992e203c439423791fe08da2e3cb1b183d14463078cdc85c33d041708f3e89f3008c0108b368247044c08b8c80823f047c0918c8089d3006400d8b36893b19246f344838d82376a235c92f16a9103664f902d093634aa116cc9f08ae14940268625098e388c68d418797ea2f5c0c340f581ea1af20b7c441085504be16182c7045904b6097812d12f904ce42c8712824b0e24575407f8fca049464a8c9b090601fa092c07f006e261c099816f024a21dc64b416f80fe) (q (ReplayFast.packedGroup 6 0x2540268c9706c2075439f4097a18214fa027c04d012a325c0ea8cd8809b326c01d8c5d16ae23e464b8343083230ac6698c77193e1a6c553804d0276029426588db150a29f41d3839d009e046c2cd817f03263ac43e98be902562882027c03b1936325c5ab8419027623e462e8c7711b6013c30a8134809f025c85e804d1fb602547aa8c9b0dd63ca401d8545192e2d5c20c8c9f009e04ec05288f918ba31dc615869b09962a1453e8ec9141a1af41ea8c351876325409187e311b614a42908181070a41ac76d90ad205a0d0c0ea88d921be3b740e589b30b8216bc504849503e608ec05b80ff06fa067c6ed8b071a2206646fa40b7812a3d5464d86eb1e523b2450686bd07aa282424a803b116a0da409484af160e02da0f9c03b16ae326c20c8c97193e04ec05288f918ba31dc615869b09962a1453e83a711b60d0c0ea88731bfa2fa409a4199888e3fc207fc3a71936433424c84af0b32152c0788931097a07cc0e680c9134a1cca05bc19f06f9025e01d8c9b0a8a325c5ab8419193e013c09d80a511f2317463b8c2b0d36132c5428a7d074e0e7446d85290a42025464a8cd3154e0e1461d81d50c860ef40cc8563012e08ec11f80b7116a1b6c626869f1c0203fa04bc097193506661f4804d1fb602547aa8c9b0dd63ca401d8c9716ae106464f804f11f231746158ec9141a1af41ea8c35187632540918385208241ac24d8edb215a40b446c90df1dba072c4d985c10b5e282424a878f16da394c6ef8df5160e3f8c0cf88a917061cac34a82910c321db486b871521622d848249035023a3fe42688ff0816f0da444f821911d1025e1de87e30996007c00c834310e601046738dfd03e618e40c98173016e025c25d8beb0b963c24119889b061e32b209dc04d1fb6325c01d8b571936106464f804f070a41ac47c8c5d18ee30ac34d8a451db642b461d8c35205a1bac7948095068607547aa87d11d92388c46e8a0d19de066474d8a4d0d7a18e427b90df07aa2f4c7f881cb0c9226cc2c88c94809b325c01d8b571936106464f8c5d11f231dc615869b148a0d0c0ea804d0a4a177a027c03b193623e45ab8c5d18ee1064615869b148a151464b8c9f19a63b6c1a181d50a32236c407858915522a9c5708ae315ce177c46e804d009e060c0cc8e9b0c72187431189291bfa056c1d38283192a12444f184c9098a129444f813b063a05e22c8c5c1024616bc3c58d11092a376c1be90bd03a219445cb89531481162601d83848247326c80290070246047c3778a7f0c5a2ec22b4c019003e327c0528f0116061bca2a2cc9b0f8a327464d803b18ba2d5c47c8c97068607546158c770d3613dc7118e9b026a25a229fc72b1b6913462508c9488e31b943644135826a0822226c68d1c79111e4158dde86fb410424d837c8253394c764812911b237d476e8dde825b3274597812c8833310447c8c5d10d10fee1d189da867715a4321885d117a2e220a2c5f502890cb619d832c870b2a7c5ab8d5c86fb1e3c3cb43399c160ad43be42a38d2a1dca12cc619052108166ee814083bb198c32e8616820308f411c823f0476134201dc095192a00ec5498999120903d686690cf1766179c5db8204807700ec07a80f701e62dca07ac09503ba00ec32c86cb0dae03d464b81d510fa106464f8457192e0d0c0ea844d10be0a8c2c4810083bb00ec0ee80f301ee2dca0eec095192e07541d840f5807632745fe81dd01ea03dc0798b7283bb2d7464f8457192e0d0c0ea86e10cb22c5c7118a451d3625fc0bb81018b2211c41e58b7281eb025464b81d5076100ee0ee86610cb6025437186cb0dae327c22b8c970686075464a8e2301ea291412c803b089a0404264885f073a0ce43fa859b157e063c0c984471e16380408d83850b2e1f4a19cc09503ba1b5c3658c9703aa0d0c37086e30cb603d464f8457148a0964226803b0202217c1d384c916ae21d43308c950a7e09d41b2836119361f8c62e83390fd61fbc1fd8c9b0dfe0df21fdca8101921cc460a8aa71296259c75d86f286730d8464d83a70992115c64b8343192a0c3455f8a81019230544a988ab070a2f8c58085970b3237f43e94259812a325c1a181d5192a32745948bfd04b215143fa853f04ea0d941b0833884b3325c0ea84f7093a3a6c12c403b993e115c64b834303aa388c07a844d07f621f411d861f10e60e7408d803b0b350fee64f8457148a325c0ea83431c461b2c36b885f12ea06f41ce85df1e160fec020818f1cd911367118c9f08ae325c319861d047e3a6c30788731e1625fc329804f160a0e9c2268a3083bb20340ee80f7193e115c64b834303aa1a1466f839d0c3d077604a8c9703aa199c561880d0cae327c22b8c9706860754711861f073a166c0c781dd1e16086408d88728c3f388c64f84570c3e325a18ec181129e1f4418e480d812a325c0ea83b08c3f3b5c5c5897e8baf0d945d845cf8352175c2e7460f9c4626144bf4419993e115c64b834303aa148c30784190c3e217a0a0cb290fb205023fbc5450c8e3832231cd3721ae1db43c88b6116da42c417590c108c51cbe4d2872e8c8f2eac64d41a58c8e06923f1c9ad1656306a099cba9174e04cc3fb4245848a3a7c1b841a586d206923dcc7b9053104ce3d481328fc3437c3b647dd8dc62c94579473199361fd44aa8bd111361cc23dfc1ed03de) (ReplayFast.packedGroup 6 0x6746018697161232643eb81d50cb22c0c43c80b117d229e44b883931a9a1d4c00285ec81632c240488a03179e3692056c9630bd9015664c8c97192a014c64e80550cce13bc6ad86591935015664c8c9d193e02b42a083f1067a0152056cc99193e0f4c34b81d90c2a067464e802f067a385c6998d8d1612087c06d8d890fa1015634b81d90c2a067464e8b090b92347c3e9821102ee036c1d6838680a707cc64c8c95192e075419e89c90c2e326c1988c9d16ae199c085810d0696014c43a86670a8231745ab8b0d0fb6067464c8a930bbe1f8c28584d11a020a9c4a180ab102e36943a2875317d20a5c10989cd0e5a087c110843480a7325464c8c97067a185c3ed81f3161a232c0558883033a1a1c584865b0cce04340858b73215a3d5471f87751e2a07244e581d51ca606e446785af193a165c7ed83d5152e3fc468888d91e3a27241a58ec90542344c22381e91fc63ca47998755037608b415a854116ae0cc42858485015a02c402a80cd17d234cc05f8052819b41047ed8f15193238fc64a89cb03723c747998ec90eaa06ec815903520921a1c86f88d9033a3fc464e8bd31dba192431484d7047a018443980cd0461121619e819d0d0e2c244658c9d0a8207541b1848501c637cc11282190d03033443944af8156232a0f9cc97067a327c0ce8697161232747aa8ff11fb638fc3ba8f150392326464a89cb03aa394c0dc88cf0b5e34444e48f291e3a3ccc81684bb0b2e0f5454b84950cb6126c19883690c2e367446c9041217a009c76e84a51bde06ec81a904903e6114c58184f311c63c443e886391baa21cc30e8753037a39d451541f3a15a1e3c45482b51c1634dc3db90df13963c5471f906b08c63b2463888c7095d044e85690bd193e126c82088a9205a40d48248e0b1a6e1e3c15a846319b631c467780a5022613a43b581f31b9d199e3ec8ab68787115c35587cd16ee093c1e146658fb235da331cb250c8114fe4a188170a7e1ce2241c7d711820a3c1e684828cc32c9454f8ccc8cb714bc64a4659805e219232bce531fe203f4143434f869e188c28b868083773fc428688df037518b682484e918ad189e64f8697014e132c229848a8c3f2cdc59c82ed0691183e025833d0fd116960ea833d033a189438085a48beb3c54684848e8b371b842cd430782ee0c1c50f45c384d209842fd4307993a0c1c0bb80d1070d160e1d6858288532c0c510853313ce0a3a066c649193a3c340668429007a0ecc0bb8e050b85169619e819d0d0e099c5b98de516121694548436f8eb20dba2f4cc9d07ba0e1c03e8b31181d177e34d869719261e922d2c19b0dda16922cdc56b162516663128687074a1f54692459783921ada21ec3510421087621e821c85471edc47882a28903327c24d86971c1634dc3db8695052218643b690d718e213c4775439b8d2e11743ea8b0e852f0e6c14b4477994a300c23b848105720aec54045259fb63f8c292459185f22e1a2c4cc97033a3c622b4c56b192e353c69180d70c2a0674343826703c60cf478c45258a4a350a2a2c7bb05d514fe1a88d0c8a4b2d0431442879c7e0a1a26bd0bd2056327c8568e3f0bce36bc3d38e0b1a6e435c46890d3218242c41728767050d0ce68209035045a0ce2268cc33189d12f61a089c4850f3c546e484f909d236b414344bb9bb626e427c84e91b5a3382141ce3f05050876025821c850732547298282850f2d0414344afa15a2d8485888f121822344869877119de1dac76182870ecd129671f8664893b012425b44918d2e1ac46f882b909710b863f28b2b1996200a123ce0b048e37220f9cf150bce126476181f2848f3c5446b84d705c2091a223ce2119fa10fc4db428da15a42f45c18d3706061edc34a828d0c321db447890b1088e1b4c5b042e185c22fcc530448f9aae342c14d4145828a40d204bd0ad217a179c04b44838f2a1ec219cd0490671111e5b68b831a6e1edc3bf8695219a433c14685e91776186453087a0885f2c2c6b687a286870f1c4a443338fb6338c55a42dd85ba3992175d0d70a7d0af65a38a3884eb22a45c183030ece1dac8248b6104e90a0e4e5828684eb42cc3b783e9025507ce6f788c71a610666859876f0a9e0bac3bb413ba1661dba09ac1e3067a1a5c30a809103c60cf40ce80bf16120af2095c2eb0f2504a67f786fd1939046e5b58b68822b213c6a640ff867a10ba013c697192e18540ce8cbd03c60cf43ea80bf0416009c37c8cf91172168c3768b0914f502de54f8d98814b1edc334404f96ae0e24611404d938e27f201dcb57009e00ec0268c97068607541bd837504e902561d9859a809b02940268095016e325c64f83610686075405e80ff06660454604862711b61abc35085210a52046c49f4115816e15a464a40ff809a02dc64f80a5192e325405e836103aa15a4604862711b61abc35082c1090502de02780a5192e327c02683610686075405b87f5192a2afc07f858d1c4630243fa88d506e20eb41d18e470b06206c34586910862152c5768c4d160a21cc08a848e81ff013c52880b7992e025402681d506c21cfa052cc970686075401d8c9d16ae029454980b706f502960528c9d01fe1fd424e8c9481ff013404a8361192e075439f40b79b8a09d2052cc9f192e327427b834303aa02943fa8dc5192a0edc7118e9b11aa0dc41d18e8c814b))) (q (q (ReplayFast.packedGroup 6 0x32540138667000a325c0ce80cf193232ec06d808920823fc47ed8f151c7e3b2414c8f1d0eea07244678d5b172a34442cb8785152e3cac79987d709ea23645ab8b0d139642f48568a93081e281c2688113004e325433386e50009044e43a8edd05c213fc4238a711bde12643258fe3088e07a47fc81131fe23c5414c8f1d1e6613d446c8edd09fe37bc3258fe31ff2437c820819d193a0b7458f811d045a0ad43d38695052218643b690d71a6e381c6e4864d1ca5044e815841f21be32ec0ce833d03aa0c5436886dd18ea044c6d7825300c20dba089c8a9056a1e9c34a82910c321db486b8d371c16412481a811d09f213a400385531a0102263eb8b57161a316c5478b59011217ec2e184d11a02095424183cd0e8a2b1c29f40db800a325401386e30ccd033e0028c95004e199c64d80cf0dc6356a067c005192a009c3338c9b18ba326464b8b57193a0cf40ea86e30dca338c4cf899d04d202b6333854116ae21d462e8c97033a2c3464c87d9152614242ef87e309a2340415389430156369440b8be90e8a1d4c1e2829710e619244e6872d043e10d202ac2d90691009e05684f5205a3f6c71f87751e2a165c0e48055000a3b2414c88cf0f0a3c7464c8c9711b2009c0678edd09fe17d454b84951fe2344468490df16ae32543eb819d193e1a5c85e8c9d215a0c7c19e81d5062a1b8c36886dd18ea37c416e8d510c3e02ac06d8f2b1bde192c7f18ff9023a40d42979041003a07a411690491a520ad42408203109e25c46a640db85b2327c4858c5d056e35cc119823f0fa2315426f83a317e102b664c80271936242c64b8c95134e075402a8005019e317419e8c9f0d2e0c7c37187511aa2134c43c80ab0fae06745818aa901622d5c3eb8be91442364c4608971051e0e240568d4c819f01543728004819b327c229869712ae3c440bb4055992a009c3eb8c97193e001464e8ac916062d5c1e986410852392c58187d7033a1a5c64c831f067a07546998dd50ea22c246a887530ffa1f4405583ad1cde0e0c0588d270d6a25ac018c96f10f1009e8168fdb1eaa326464b88d91e2a001401386e51976325464f81cb1e3a3b2471f8edd09fe34247948def037640d43ba859707aa072446785f5152e12547f88d13083e437c37181d5067a42f4856849b0f2231a415a8c9f08a6067434b8b030fb214bc278904112ae3c4482487d1090221cc31c884f0ea628ac40b83a71ce5009e71f87751e2a165c7ed8f5507aa327c64b86971932075419e88d9033a40b40028c95217a3fc464e90ad039241ac4f88b030fb2410424d8b5700aa096c73f8df106c20b743d5837706162cdc055849511061e3c5b68ec9004e0a6486f8f1d119e3b742d784ff1a22344c68484bb1fc622a47fc8b83023a34dc81a8cdb022641248588f2b08c60a8c23b82b70bce19b40188df280ab325458186f30c82327c4f8849b208241ac71f87751e2a165c7ed8f5507aa325c19e8c9911b2067434b902d000a42f47f88c9d215a072464d8f2900aa2c0c0ea833d033a1a5c31e85fd0be2180c2da85a3074e0e8c10585890ea622e4515817b00ce2efc4fb816880ab437c76e81cb1d9213fc78e88cf0bea344c6848def152e107c0dd84950e2222a466d811316da2e0c8588b091a6e341c1514005800a014c64c8c9d192a0334002826900aa2d5c64f854109361a5c8168c9711b206747ed89cb217a3fc48568e3f0eea3c542cb81c904ce00bc32c833d03aa1f54131831114ba2c0c4008c9b117a31747128aa7153e3b242078aa920820a641478c111e3a233c5108983131e393421e8785100a280c0678697193a2aec033846d1dce036c2c88736819f437c76e84ff0bea2a5c68884950f1e033c8678cef0bce05ac31381cd1375033e06780811ca5033e7f18ff90672047459b8e1510f22e1a02acc9f192a033464c8c97000a1f5c58185330d2e09a4133802f0cb20cf40ea8b570faa098c1888801193636f43c48c5d0fc62aa41e986410b8e304402a8875100605b423a8737106a226c4e98bdc819b001464b8c9d16ae36f4604825b1e52326c64c8263193e38fc3ba8f150b2e3f6c7aa83d504ce40b446c8c95139642f47f890ad0392126c76482991e3a233c79985af152e344424a84bb0f2203347298755037640d463482b5019e1a5c3ea8c9d117a15040ea833d033a18542da8e171576009c3e98c6700ce143c1b4846d18aa036c17b8e98819f437c76e86570ed2382c2978d3720820a8c3de90b0819b40b471f87751e2a165c7ed8f5507aa07247648299119e16bc54b8495193e126c64e8ff1000a096c7948f1d1e66344425d87911932098c64b86970faa2d5c6de81d5067a099c46c8269192a41ac4f883d30c822a9c55490411152015486f828d1dba412427f90351bde06ea02acc9d1606326c62e863d15761c14013817b00ce32dc4008eb108da27dc44d8727103e050c5df873d11163a4a029c26904ce096c64d8c5d16ae17fa002cc99192e3254029865b193a015400280cd0cb2326a066c6670a82326419e8d5b03aa11a421280cd05760acc15b82b9046608f406740cd8fae2c346ad833d119602ac4858b5718ba21a46198c39084a1a1c4d3819d10f202c45f487d710ea2f4c53c8bfb12e227aa002cc9900a6325c0028659193500160298055193e325c64a890b134e0cf462e8d510156) (ReplayFast.packedGroup 6 0x32ec64b4031993202245ab800517fa00f40188bc9162e325c0ed80bf1baa08e403a40319e2a326471f8c951396394c0dc8f1d1e523ccc64f849b006240b47ed87750b2e072446787851eaa16bc504849501122d5c0028bfd21be42f48568c9703aa02b40c088c719c23f8c0cf8a8d0f22033c2978c94819f3b243aa8d310ce60ce46778b17017d02b664c8c9703aa236464d8c9f093600c48168fdb1c7e1dd478a8597039232544e58e530372233c3c28f550b5e282424a808916ae437c78e90bd000a42b405690410f1e3b241508d131fc62a3459487d919861f8c27b8edd17c602fc62180f50ce60ce2056cc5d16ae2ff459789f505d205443da8d8306be298c3ae875b078205e40b18aca8063099c01e86e3193e326401881b10ae60f0a018cc9f0936099c01e86e3205a3f6c71f87751e2a165c0e48c99192a272c72981b9119e1e147aa85af1412125434b808921be3c7485e8005215a326c7948c5d192e067446c8d61067a07543ea836516120cac3ed810d11022dcc638803104ce2d5c5fe825102a204b40da836301c500c6820878f1d920a846898fe3033e22a415a87a7006223647aa8f151a863b743144031a06a41247058d3721ae234486990c121620b943b38b0317ee00c427b80bf11d5022664a80051aa6022204cc3f915f2305a046c85115bd022664a808d007a15a40028c970c2a32640ec878d16ae2ff41e7802f00860cf464d8801121628e42568088811b326464a81ed000a0f3c64f803d17fa2d5c64b8cbb197a0cf464d8c6718ba0d9404682691172055452e817b0111023634b87d5067a32f40ce80ff16121f6c086888119f222343178d3c81130e2465a814080fb2aa4781407589e20332029c61d0b4616a406b85dd02ed010e64f8c970cb231d473f80bf1baa1b7462a80cc803f007c175403d800a2c0c1dd8c94803f14448604005993a00f402983dd193200143218783003e0ef41f18541005208a46e38439070e22e40b9843b00ea1b743688b310b4e01f42ce81a903361c7c0218243089901d664e878307c600a41de83dd0a820e1c5bb82290826143a021cc9d0a820ef43c1802904520f8c45c81730b4e01f40cd83dd070e2cc42f4804305521a7c24e401f803e33ac64a4053803e2a4c4828c9480870cdc25e403d993232740298061000a190c04483bd052a00f4021807481133254333801e80a7326402981d5192d014e046800519321e0c64e8089077a150401482290132014c0468005003e03846ad40999936096c1b08ed30356159c1f68390811332640468053003e325c0ce8c950112007c64c809912162dd432c4099934e1ed462f890b0fae2c3439980991ab5022664d86590fba022204cc2671cb600c44b04053811a325464b8099011a001464c8783193a150407083bd192e32ec64d833d033a007c586864302162ddc45e833b0002119c10b83a716ae014c6e189ff0e8a087c31c8a2a8133326464e8005003e32ec04c80e1193638c419e8a9316ae317452e80ad1339026619e80530655023600f8a93120a325200fc005193e3274046845d003e1a5c64c878316ee325c1cd87d502c9023664c8c9d003e01840028643192a0ef41e9842b007a010c03acc97033a014619e81d50425007e00f800519321e0c64f8c9d08ba1a5c64b87d502e600a664e864300ce0fcc10b401f992a327c34b80050fb22c0c014801f014e28a464b8e4b17d6067419e8d40805332740028c99192a14bc1de8b030fb21e0c64f86970c8628a41e98e4b192e067419e81d50faa01440b98067132a10ac0148d330426188c11c87d1084611046af4051873a16c2022c0a1194900462018464800b01140028c970c4a067464e8c99067a0754380805700a2150412f8075000a004464b8045193a0f7464c854104be02345ab8c5d0bfe09a40ce833d0c4a07543808a930bbe31f458485a1060e106c10a408d833a0cf431281d50e02327c1d286970b421aec35c85e30bba1bb404684c515b2227c1878d2c80eb326c65d825b06c2155469d802f10da20b42ab8177035a335c04c8075045229ac58c405180a233ac64a405199320114028800480af07541ee8067021a2472022cc950fb22ad464c8c97033a0cf4002862503aa1c0464e801120d6236421f8c95217a3fc48568e3f0eea3c542cb81c9193e40b41d286970d5216845ae852f019e2d7464f86970faa067419e862503aa1c0464e83df0c7a1be40338045157a085421b8056819f437c0678cef1d9234cc03282991e3a233c068841d16063a3437940d18f0a1e2c24a837d1bb634442fa82a0819f327c34b801f0042015e2768c0918f9014664f83a50d2e32741ee85410c4e1ae426484c5093e128c1c3807d0876066c02886d10dba2cc454f8b7d14ba300a028c43b153e01440d28a5d16622df4601405186821882024c067117100c6538888306a212ba008c011000a325c312819d0d0e325464e8c9904ce0cf40ea8e5b0d2610841c5898b11962c242d28177047e02ac02b805100920e847688de10b4203b406880310a0a242403e8539113d00c6699875303aa0cf413389590fb22bfc6db8a8101621ad432e86ab03ba20040184011993232540028c97193e18941d28a4b0d0e06742d08011193a099c19e81d50b321f5458486ed0e020f8458c8307021a0f4a013c6ab14090016067825b193a)) (q (ReplayFast.packedGroup 6 0x254c0e841578a5e3252089c45d03a62dda06bc00301ae002464c40d7992e326406b803d16e1036e71f8d97168219ba06bc003192a326c6cd88bf118211ea001c003000a325c19e80da8007000c0028c9901ae32743708dd681af32540028bdf0006044c5a286e117961de422b8689192e0ff406b87410d563bc473f884c81af044c820849b1c7e1dd478a85971fb6058c7aa83d50392055c00280030dc23b743dc88cf0b5e28243ec8b031ac63fc46888f1d192e236406b815700062c0c379864107fa00140898b450dc21de464b81d50dae1b2c4c484570d4e0ef403789fb1cde130406487d1137a2e5c5c88c210d7e0d94328824481af129468984470f1e3f8c2a790bd1396437c8358c9b1e523ccc05681bb045a2e0c18187a7156e40b466d8ec91616035c3344163800600140ab8b030fca1b845a28bdf02a2364c09241578dc6000a0a8c8c11795044e08986e30005044e3318c9481c31da477140cd89f63a4a061c19705b5018e674848d1c6e1222001c00301c20332001c00300c6001464e8dd7192a065403e82d680c7325c0898c9b1932033400180050d5615042348157192e044c64d8c9902a2033400286ab0a820f5c6588063018640b40ce8bdf1aaa351c2c58b8e8187001464b81131936054406685410d563264658806321be126c7ed814309ea3cac78a8e3f0eea3b743dc8f1d1e6633847f181c9177a16bc5468c9513962d140568d311a8608b42cb8785141233f40f488d908d241042a790bd206a41247058303131235546f18d471d923bc42808283059e019c3b380c305ca10ba0abcc9f01c627745868a93187a1e5425884ef168a35546f18889051e230c77884dd1199018e64c86ab03b218f4031850082a314bc64a41439b6621920a0cec90cad04f65a28bdf1b1e273c69f813d07b22b040ab8da6826f2d145fe8136825b3c5471f85248227000c0898c970fca325419e8005168a2f7c2078d551b260dcc46083890df625c40ce82788227033464b84ef193103d66e48e7f166d018e344806100ce1fcc12780c300c6130c2aa40ed975a17da067c0cf1931038e64f8a93089503360018c9516061f946b18c9d000a32645b8857508622d145ef8c97156e14cc4f38c9f051e2f2c0ec80cd06c2151c4d840cd800a32645a28bdf16061f9429989e7051e2f2c0ec8ac714a6308419e8c1d034615d45958b1b1936269c06688990a4e1cda067c23d00c208c2015cfdb0cae3b22001c005169a00ac5ef8c97067a036c0018afd0b8a2f2c6a388228007325c0158e69076204340858b73192e0cf4015800517be39a464a83b10fb6141c58186890006033a06dc55f0156232a06bc76b0cae1d9a068cc951396326476e80ac819f0cf40028bdf169a39a41eb8c9b0d120ec427e850b09e6141c0868d8b1606067458480cf0dee331464c8c9d090a0d8c78880e30fa2089434040cf8d1219dc35a83b10fb60cf464a8005152a18544278609106619245cf8ac103fe06d43ff80e2814b32544e58e531c7e3c740dc8c988057033c86f906b000a2f7c71f87751e2a165c7ed8f5507aa325c19e81c9169a1bdc5e58ec90c92351c64c8edd039613fc1d888d913923c744678d09192a394c1ba841519363ca468985af139612841e98703193e40b482086571fc6067c50481bb093640dc23587690ece2a3467e87111152382c3b5830321661dbc05290bd00561712067cc9719da1f6c3528365192a078c581833d094214bc55b86f3193a0f4c64f8c21183a033c73f85471259033e06688791cb5033655b8c9f0d122c0c0ce88cb0c2a02c605580b0800700140018883110a04f405583a70b59008685e854f11d9006600c80208047008c1c34021993600844258cf11b8101c62f68bb500e102b671f8e53094a3322053c63b0539022664b825b067a0e2c694407b99360d8412d886c80e328f42f6405981420c9a027cc9f0d2e05cc5788add09d900c627482f31671001664c8005004a325464b8d530061010e372807480630d5419e8c9f0d2e12842c78064804b32540028025173a00c201ec6e30cb100c664c8005192a009464b803d006212840388be903aa010a018c0050062009401e8c9b00b2159402740599932001464a84a10062325c01281d5067a327c0ce869700f62fa4469880514061754066851700b101ee0028c95004a00f4038c78d00fa30bc76a8d92807b009464c8005192a12840188c97033a327c34b85630c6e076430a826b118a1b641bf8cff00b20a7474e8537007901660ce8c9f03f61a5c64d89a712160cf40598211014e0a9403582f900f6016422984e10a861cea02cca67193500960028c951aa600c464c8783000a32542508c9f0d2e325c0ce81d50faa0224671845300fa142427883b912ae21c40b980710fa205ec02c8be900a2071406680250c8a263204cc45d117a026465b81728133190c2a083bd08ba22f40b98b0300ce38b451640899932001464a84a1192e32ec64f80311606128464d81d5067a067434b878318ba13dc66a8d3300e20e744dd81811612029c5bb835f04d20a94400887880eb07543c1847107ee026201ac03510e5013e4858c5d1dd2016c027407183aa0cf440280bf14f6335201ec5d1193e1a5c67f85d3037a3a7403880cd191e1582018c005192a354c0028c95011200c43c6805b185d00c664c803d0062) (ReplayFast.packedGroup 6 0x57664e8bfd16ae326c62e857d11f22c0c3ec89470fc607dc0b383351a921cd44a28745180902fe64b800319363d5471f877519323b743dc89b30b8216bc46c84a51bea2c1c7ed8f290dd61af41ea8a091fc62a3467e81e902ba32544e58e531d921d5c6a1822d0f8a038c8568c5d193e40b481a80b3060641042b686150fb2251c0ea88f90afa260461a812302be42f469b80bf0c2a32646be86e50ade2ddc07f40bfa0d6336c85888f1017e025a0afcc9f093640b48208fdb07d238c483584a119b63fc48588dc90ede1d9c3b5854482bb000c2be90df1eaa38fc3ba8c991dba1ee44d985c10b5e23642528df5160e3f6c7948c9b0dd61af41ea8a091fc62a3467e81e9192a1f644a389cb1ca6075447c904116063b243ab8d43045a1f1464f902d093640d482480b30606038c4c08b5718ba1f8c8568c3510ea334c0918943154e2aa44a2874502ea226c4a784990e561a5414886190eda435c38a90b105ca1d9c6e48ff1033a249427b8da482b31f6464a41579606392c4b28d7a82972bb47258964822b30ac3a786b281c730fc613408d811a325206bc2c3058e075411940618f320452001c061193a000c2508c948007018464e80d700063264254800881af1b8c0308c9d00063264071814b114e043408585811ae2035a0a5c14b1931035e64f80d7161a2a4c4598d4f192d052e1b086e31dde07bc6c58c96823f326c47c8c5d166a240207ec7db0651038e0308003192a038c08b8c9d193623e462e8bfd0c8d039e42780e681c7038c030800319321b8c64a81ed193a326c47c80fd00c21b8c64a8c9d02ba354c64f40fd96ae31745fe81590bda039c5948e0c81cf326c3cc883f06ca0ca4708833081c7018400180e3022e327464d88f918ba2ff43238c9481c7038c64f8061193a326464d86e302ba2d5c62e8eef17fa07bc64b8c9502b20812071cc9b0006310447c8a9312cd035e64f879d01c5034e5a88d928167410424d84e480c302cc001806114de002464c40b3992e018406b86e30006018405984690d56039c1b187cd16ee034a073c6e3161a2a4c45980d3021604345b9846716ee09dc64c40d7956e033a069c32f06c23262067c7d9192902ce0308a930006310463c8c9a80c3327c0308ac5192a02cc64c80cf00c21b8406b90ad1936000c47c8edd160641ac64f84a10fb2251c55f830d1af61bcc8208b2b183a057485e857d192e3b240698c9f093640b47ed8f551c7e1dd43dc89b319ee16bc4e58e53094a283c583819f11522e0c69b90d711b23ca464d86eb0d7a0f5450484950f1e2db43db8ff10dc2061407e8cdb21624304869861107ca0a44305876b0ece372408f85d71ac1035e0018061019e32640f686e10166327c4f384570ab61ad464a8c9b11f230fc4a88aa717be2d3458187d9128e171c3f180d70afa2f7c64d88f906a235144c9833108a20d94456883f176227644a0815f0319035e43d883301ce35240e780d702f1039e5ef88ad1762035e75089d9110d033e00180b319322dc400440b380c232642778c9680df0a3c6cd4061992e055c06b8003019e02cc0308c9519322d5c1b081d5193e0f4c4d882031de22f4c5f480be80c332640ea8f55192a15f48168fdb1c7e1dd464c8edd0f7226cc35b83d519ee16bc5048495160641ac85688d9193e126c82090df07a61bcc25086410fb2307458d8b2b128e3b2427f8df5160e067c4548b8302961a1464c845710921a9c1de86430aca01bc4fd87d10b9e285c064806101cd052e85e8e53030a40d4824846301a712644478a748167035c64c81d5193e1b8c1b1814b193e055c24d9041205a035c7aa8fdb1c7e1dd464c8edd0f7226cc35b83d511b207542528df50d8616bc50484950f1e1b8c0678d9d06c642b486f8003160e3f8c0cf88a9056a000c64a87d9128e326c79486e3193e1a141ae90bd215a126c7aa902d1fb63b2407e8d43206a41247058d370f6e0ec464d8f291d9203f43718c9f0d0a0d7462e88f9217a3254856849b08ae40b4085810d09e62ddc3e58b7310e2064c6bf869d0d4606d44a7849921ae234486990c121620b943b3833d069e3bac0598b3909ee034a0a5c2771c11033e06b8c9903aa327c0ab845720823d5486f800317be033c5a2816301ae32640ea8157193e1b8c2a08d9d02961aac36a8361104203146588cbf139201845a4853b068a18cc5bb83b3105d052e06b8c95000630fc0678b4517be326c47c8c5d02ca1f6c581894702d20d944498bb1106627641178a33170a30640a5816082d332640ea86e31b15059664c81d50dc60ec20b1c6f71aaa330c76481630d560d84410809f1de221346b34163993e126c8168fdb1c7e1dd464c8edd0f7226cc35b83d511b213fc6fa86c30b5e282424a878f20d6153c85e81d519362c1c47c8c5d033e22a45c183030f4e32548358c9f093640b47ed8e3f0eea1ee44d988d909fe37d436185af160e067c4548b831fe23ca464d90bd0c821f644a38e5301fa061466d8b0b191a1dac3b38dc909f2047c5d88365106e0c740e78c80819f32640ea8c9f02ae115c00186a7077a190c64a8163193e055c06b8c990d4e0754371855107621b8c64c86430d4e075422b810b021a1fb433b847f076a2ddc0c581af019e0dc20b1c3d31606190403784b90de639bc3e880c9184230744de80e7193601840bb8651182a)))) (q (q (ReplayFast.packedGroup 6 0x41040048b951e66126c78a8a0909ea332424a864b0f1e3f8c0cf88a917060c0c02a90bd0f4e3b2485e8c9f09363cac64d902d00063f6c71f864d0ce6336c58590d70cf20a4430c8611004242cc3b5819d0ece0b7407a40558056001c58187e50066327c64c84a1193a07641de86b1036632642508c9d16061f940a5836115b100ce5498aea805732640158c9d000e12a400480051082325403e82d6805732640038003005623fc724800880573264003800500062d1c0158c5d121630ac51c8c970f3e32cc64f869b15c607b43f28c95134e0cf449b8033000a001c001802b168e28e45538aa905ad00ce02a826b0a820fc431e83bd1cf210cc019870d01922bbc4cb84c90ffa0dc42e585b70d5a065c048871f05da291a02ac541168e31744858c2b186228e45718aa9154e02941f8863d0fca2c0c2078bdf182204f45fa802f1306250c62384071a3210b40ff876309b20332015cc991936000c0028b4707e218f40038b03192a02f40158e3f0eea326476e87b913663c544678f1d172a326c27a8f2b1e6632544e584a51ca633243258fdb1fc62a340018007000a2d1c33080bd192e02fc0dd822d013242f47f886b70f0a282467e81e9014e41040ec863d169223642a783f104d600747648201206e381c82483030f4e01548168a931d1e18ac2f0855306b632646588913122a2a4c2a087e516062f7c061854119321d144e98a2d00da301c22483ab0a01030e5dc8dcd079a06743a98c910e5a1c6c14280e5105d015624d90bd09ea3c543b382e51616435c33c82910c32184401090b300aa0702015cc9f0abe2a4c74789dd0bc21e6c3ca802b122600646668bdf14762bec11781831086113c14240bf8dca050a04ccc990af6026414f8c9f00023a3c4ee8bdf045e0f3205ec007000a3254420807d05ad01c670387670ed20c0c03840a5986e2fb4384409b834e030a04cc26b193218dc0ec85470131015634b819d00aa0b7459e8b370562187a04cc4530a8232641de81b31a4e1f9c18285db0185001e0038c9680e30b940384077a1660082030cd79185100ae64f8c3d0de1001e0308007193a128464a4007800e01844f88c94800f3264030802b1606001c19e8c950de6199c1e98c9f013602645818061192a1f6400380050cce327c3798c0907a62d34015863d11b20cf462e80a51e5227242ec85830a8e0dc403b81771bd615546678ef3017a04bc5a9893312722d6a052c007000a153c8208061000632543338c9f093640b47ed8f551c7e1dd478a81c9014a1b0c2d78edd094a36840cf88a90b2e0f5450484950f1e41ac5c18303217a1e9c68484a101a206ec66d8b0b21ae19e414886190c220084859876b02821d9a04dcc9b00f6160c2a3869700ed02660308c95000e199c64f802b02690186003800500c20cf401581e313fe0d94372805d193232ec64d8b5718ba01d404c407f98ba2ff408c4061993200ac372805d021604341a5402b800e0014015852f192900ae03080071eaa000c0028c9911b23c5471f87751dba1ee478e802b1d9213fc6d081c9119e16bc7ed8fe3151a165c1ea8a0919fa437c0f4854f14163fc4022406194163272022d0411fb63f8c8358e3f192a394c4e5866707a604b46218c9f205a08b40df903519b6126c5c1830300e242f41de8275050e3cac2488f288057001c00280610006001c0028c991976326c4338c9f192a14bc24d8f5511b23c5471f87751dba1ee478e84a51b423f6c0e488cf0b5e40b40cf90411152165c1ea8a09092a07a47298f291396332403f903501660c0c8248a0b0a9e437c0158003000e001464c8cbb1936219c64f8bdf008900ae85e807105ca1d9c015406194163272022c33d033a01140304099993a2f7c3ed888101da2c0c448403189f200c203fcfdb1e2a02947948f33000a2f7c66281ba80e32c2c095406188ba074c0898173013200a202ec6e501fd001e00380030709007e3ce8db68037006c4a2874b003d001e64a8c97017e001c64e84a119763262003cc97000d007e4a287530932179c3cc823d19422052003cf551fb638fc3ba8e53192a272c64c81b913661adc1ea88d91dba12946fa86c30b5e2824001811b0fb2036c05f80610a8e0d842c68371128e179c24d8b030a6612847f8906b208215f45ab83d30cce28a47258deb205a2cac03f8d270d6a125485e81ff075a1e3c0bb800719ae151c64c83610b1a0dc431e856d11f204bc16382bb01ae0174033888d0136123406f8eb50d9e03bc4e4400784963f8c0cf8ff911522e0c181801f0d9e001c4818745128a209c6728bc517862e8c0ad8070803f0d8435240078d421abc1b585bd000e42b408e8d37003d036e64f8a93138101865818c950fb212847f889cb1ca641ac8208f551fb638fc3ba90df16ae0f4c33385c714523b240e58c991dba1bcc72f8875193e40b459582df13660d8446c8c091042126c36186b705921e142d78fe3033e28247fc88a9092a2e0c0f4830301b632645ab857d0fb2251c47c80e311560cd420b90ad13261cbc0308241093208cc06b837d058a047a06dcf2b01b6336c03f90bd161604ac151854f155d01fe358807f1bd5047e2e684b6823702fc65d8c9881cf046c3a287c0817f325c05f8c9903aa057c64a8c9b193a23e43ec8947079e047c59480e717fa21120afc003017e32746628bd9192a) (q (ReplayFast.packedGroup 6 0x189441d81d510620cf43f484210f06327c03283a50d2e2bc45f887d5080a2174027406f89423fc202fc3a5067a01945f8405598ca03b2015c7e504fe2a744e14025913231945d68bfd168a24aa001c00304ce000c12d8c95193631740158c9d17fa2d5c012800304d22ca40ae87f71e0601f45638a69129e2a9c0a68724807f115c13e867b16e60ecc3ff402b807e000c139802b004a09a45ab837a807f000c13380250056326c0018c4104d2260201ac03f0069011647b806f022223dc3f2806f020e3182015c00304ce000c12d802b192a326c012857d000609a43ec8b5713020dac43a87e3124a24844f5402b8006099c001802b04d23922015c045005632542508c9f0ada2c0c0018c990c7a341413782711176280438280670ff208ac16082bf0a6a0dc45408c090de501167948e3f0eea009464d86eb0d7a3f6c0228003192a0c7c7aa83d5062e0c3c01584a10fb2251c4e58e53193e126c820906b205a326476e8c970c7a06e446c84a51e3626cc67b8a0f0b5e2c1c504819f092a00cc3c78b83060601c40158c95004a01140018c9b1932325c18783170c7a3c6c30a86db0d9e2c0c64f8563077a19441228d7b1c9614b40ab8beb0d6a017c02a84ab0b6e019c1c78193157501c685e80e30bce42b469b90d7012e3b24858818519b501560738630808b327c0158045215a326c64a84a11fe21f644e58e5309364104581906b205a009400182691fb638fc3ba8c991dba00240dc84a51eaa325c4d98cf703fa283c0f185af160e28247f1819f092a3fe4019878f17060ad402a8c9f1932325c2b680030d920fd445c4055a17a2d5c62e8d371cee0dac61d8123023a336c85890c10fc6006c1754045804a038c64d4033a082126c454402b80560e14012402b993e15b40018c990c7a07b401588bb1a0a04340fa80670456071c16080c48057325c0018c990dca327c1f88b571936009473b856d10fe02145bb80251606000c64a88b91242249436f4025804a32740158005192a2c0c03e84e7154e0b5a015c005004a327450580250006096c64e8c9b04ce2c0c0028269192a1f64594802b004a326464e8c9509420f3c03a8c9680572d1c4208c5d00fe30ac4d289ad186e30c41d783670eba2ff40f8802b16de2d2a012c005004a000c13482670f8d00960018055063e01540018671192a00cc64f849b205a3f6c71f87751e2a165c0e48c991dba1ee446787851e3a41040028f5504b616bc7948a091e6601c424a850d0f1e3f8c5468c9711b201dc86f80450066015464a8b03193e01dc72580050dee19245a68bdf21be326476e849b208240b47ed8e3f0eea3c542cb81c90f72233c3c28f550b5e282424a878f1e3a000c12d8f291e6601c42868c9711b2326c3388cc5037600942788541061e0c5c78d825b193619c464f8c9904d20ef4014865111720dc408a8bf118d60e541264025a17a153c0a08024808b12847648ff10a9e011203bc033193e126c8208e3f0eea3c540e48c991dba1ee44678f550b5e3f6c8168f1d0006096c7948f3300e214340cf88a90b2e1e1450484950f1e0154372906b17060c0c64a83cf0376336c64b88d9193619c400283d300ee32545818e4b1932099413187050446019c45c839d100d01560018267014a01540028099169a2f7c0a880d30712134a04cc00304b6326a02ac0a521be02647f88033193e126c8168fdb1c7e1dd478a85970392326476e87b9119e1e1478e9041000a000c7aa826704b616bc64d8f29141234447998071092a12ec0dd878f115240d4059830300aa327c019849b20823c5464c8e3f0eea3b743dc8f1d0006096c7948f3301323d548168fdb0392233c2d780710376165c3c28a09092a1e3c2868c9b04ca098c1338005014a437c64b88d9014e22f464f8c9900520ee40b940a7a17a153c012814080ab41ac66d8c971d9201540cc4077a17a153c3d38b0b21ae19e41488ec90c32195c308804d00ed029664b8c990006096c64d82671606001413489810c2a06745bf8d330ea6367a04cc00514162c0c64a809900fa139c55382d70009026664a8b290fb20014001826904ce096c64d8bdf16ae02940028c9903da000c12d8c9b193e325425083f116ae340c1338b290fb209a44c087e318ba2ff461b8099110204cc63688990e6e2e940b88153149e061c2c340a580fe31741b289a5135a30ac0768c37186203a41d7884f1a7e28d45b7845b094d0266229836518ce0e7440340719dba326464a89cb015901866d088d9192d015602688d90cad0136820840c80670014001826904ce096c64d8c5f153e001a010c0611845001e5a68c228007000c00380210752002464c4021804200140268003000e00840028b4d17be054406986f700aa000c0038021000a2d345ef815101a60e2415e8003000e00840028b4d17be054464b80d300662c0c37b87e5024a355464d8ef112f239fc41c80c480ab0e2464f855f16f61e545c68c90809b375c64e403385a611f2015cb471d61009681b9041033e22a40384021800e32640158021004a002454f8a528043001c0018b47004231744858c2b005628e45548c31192a2c0c3f28533081e30442e38b431b1d00867ed8e3f0eea326476e87b913661adc02687851e56326c0038b030fca00ac019902d193e153c8358c951ca6129464b89cb094227c446c8a0f1fe2) (ReplayFast.packedGroup 6 0x6c0028003193a27b44fa8b2f016e0f0422986cd0a2a13345f88be10c0e05d41a183c7084e31aa00bc0170a5e325200bc027002e32544e58e530036000c71f8c971d920114816805b087e01c40228027192e326422980030a2a075402f4071810201be8358e3f192a272c729801b1e2a09ec24d90410eea072403e88cf000e00145a285970e060a6c171878701ce04647aa84d31c4a2a9c5548b79051e2f2a02dcc9d0036282c0024045802e006c00388670009009e00b801b000e00144338c9e802f01140138017192a000c02b801b0fb201c40024057805e0c62022c017008a000c22b804b19310116013801700ae325457f8003192e148c00d82670fb21a245498af5156a0c643718c9904be35841b48e87159a33cc6fc8191008a1f4202bc01b14160012022c2671909005e0138007193e2a4c00d8005187a1bec64a87d9156a1b8c6a982670006325c19e8c9904be015c30b810b017e0c6c00b8176804f325c00d8c99193a00145a2800319863bb45f48d471062009a01fc689154a00de76084ec804f006c0028b45193a3bb46a38c951aa61f6464e8ab3003600145a28cc31932000c64f80bd0d122a9404b83ba800f3254297803f003632543ec800500e2000c00380271932325c00d8c9b003a06740444007804e00fc64c8c970036325464d80370fb200145a28003193a2a94661814f00b6354c1aa829306260e2437a825b06c21d942a98006807f326400d8c9b192e000c0138005007e1a5c0ce86250faa20ec044839f0b0a097412b8172807f326c64a8c99192e32ec0ea87d9004e000c64e8aa51aa62cfc604805e806f325401b803f003600145a28098807f325401b87d9014e326c64c8cbb192d00de01380370036326c64a80051932325c0ea836101dd00de64e8c95008a006c64c8c9b004e115c64e8bfd000a2d140018515007e00dc5e982cd192e3b045f48d4710620d846e9404597fa326400d8005168a000c6a983bb1792331464b8d47017900fe65d8c96804f326464d801b000a2d1464f8bdf161a27740138c3d0aba1bdc5e5862b171a033c59d80771569009e00d8005007e375c64e8c9b04c2327c4ee8b0d17be32645a28003192a1f5c1908c970a0a0a2c38b8bcd06e6378c6c988c11de2351c4c48bfb03861aac36a825f0a8211a40138ccb00320404167836502ee1404064818300da1c3c42888531286311409f403f992a326c64c83610036098464f800517be2d140018a0b193a1f6433289890f7e1ca43558ab3036e0064222840b0812083464b80d10d96358201bc01b15fe00145a2814f00b6070c2738c94804f32741ee8c9b04c2009a015cedd0949006e00d8083192e00ac01b8045117e230464a8aa119320e143f2800319d60364037805707ba00fc03980de808b006c05a898714aa325201bc01b016a020c64f8aff008a3252015c01b010602d464c8c9d024e00dc01540b5992e020c00d87e5014e326c0418385007a326204fcf2b193613d435e40838036002464c4073992a128c59280b9098d01be22f8c0918e5006e037801b16ae049447c8c5d18ee1f140018c990097325c0ea804a80df3264092845700361f140018c9703aa012e19e819d143a017a00dcc950a5e325464c8c9b01fe033c001843f192e3d5471f87751d920a6464385af18de075446c80c30afa2d5c5818125093641041b08f2b13963b742c684ff04961e1c02586b50d62335c66990bd152640b46c0801b1936145475f801d0a82015c10e87e713c205dc1d980b500e622ec041401ba0d619040378b2b0066006c5c182fd023a42b4073866f1ca5020e16a817280972c0c72580cf192e000c312809f018a19041e98e6f1bd614ac101804b1de2020a062c5151d7e087406240ff81862d5c43a857d000632745fe8cc31c36286c64a8c9d16061f645948f03128a0d9c55388250eba240c1b683348187326464b81d519361aac092845704e6000c06180cf192a027c31280df145239bc3e88dd48187049464c8c9d19362d5c6618c970d0a075422b827306c232541e887d90c02030c4ff408386a2020c70d8857102503be3558de305163bc42c689b1018a0f4a061c3510185037e06f84570dc609243e68b7681cb2d841818b0b0f6e0394148861901de2cb407f40df8ae611bc3a440d781ae1ba406f4125993e326464b81230f8a326c1b081d506660dda091c7c51936096c19e89c881cf153c0738ddb01b622a45c183030f4e0394148861901de2c2c5b0904918ae2b6c7f88bdf1989047669b872b0239047e7f78144823b039407782588237000c1ee8ab481332f7c08d4091992e1894343819d0122280c584809902ed046e0a88d9308f5046664c8edd11b2310a08ac7750f723262089cc9917821c62088d0d90cf103fe86c87e081eb436430840efa1ae1f82074d0b32181039e7f28a8c81cb437c34a40df8b661c4206dc4950e21035e2d9879081a7047481b40d184720bea066c2010251030e11a8002817f183c64b4061817e018201ec03d197501460288c96817f01f450740bd8e86327a056c2e30d81029e58182ca814b2cc47438197055902661d08502812f1bd4276408587ba1b9430d805d0af218d203fc135192d01f60dc8c9880ef32ec64b40759526219c3d28c41000901be037841e805300a40b94071969a35545ef8b0302a222fc0924065992e))) (q (q (ReplayFast.packedGroup 6 0x1522044c4b30111022e5928008811310e471a4087800e2f6c64d40838b261a0c28e834681033174275402f867e00ba03fceb71d5d01c655489151845017e5498904803700c419f80a900361a5c511401b80be2d34018833f015239ec62e826900e200c464c801b03d6019c02f833f0152013c04082310c921bda038c69b1855006e03a8031067e1a5c054819b054a0bd4040804f11720e7476e805f169a3264038823307de006a038c1d5192d017e76e8c9900ea00c419f80a903361a5c5b182a5009e024c04082f516ae017c19f8c9900ce07ac11886390c922f4a02fc8b9073a16845f4801b046607bc5e5401b80623c5451b8bf304b63ca42bf801b1eaa16bc1718269067e02a473d818318ba0d9460a8737192a394c61587b50f52044c52e8aab2082320444e8cc300fe40b402f849b19c22a5c7ed906b00e101d603a8c988103022c04382a480fb021c03e407f8152288c77f88b918ee17fc1cc407d80ee022c34b82a480ef00c40194075992a01d4002803300121ed400180070c7a1f5c4d3890b03da1c84373869704ce35bc180822a80eb00c4054833f0d2e013c5118c97032e0754152808b062208ca038cb57198a2f4c7f88b97217a01c2027c08f009d01ce45c8a5f02e50196239844305e10186023823d00a1017e64f851914250166018805880b700c464f89e900b3393c1ce88b8809f02bc152404d8d9e0d4a025c2631ab100fe35e86b70dd63c540e4400d867e00343a6809d01923482002c033000900ee0048a9f18b6327c1c687b301562b2c266848c806700ec0198c9d12f6002201dc7d9192900ce01980070006166c64c403780123254592870a80670e1400440278066237c8208026806300ec64c402f97d20f2a015cb250fb2241a013c027022e41048158c9f11521b143168dae804f40ac0cf88df2056327c45486c50f5a153200fc63918a6225200bcddf0089003e5498dfa80170bb4018400999322d5c0078017001e00fc0718c970006002c64e8c99067a002400381d90c7a186c1ef883b1c2e067434b856d117230343ea8abd0436223200bc0050832005a007c03f0006001c64b8c9916ae186c64a87d9003e326400486971936001c0058c9d0c7a000c1ef8dc7192e186c03d802710760dc4007805b1cc5007e002819d1a66005c3a9837b122e007a004c03f16ae327c004802b007e327c4338008805700146208e768013326464a802b00120012015cc99193e009e64d80070016327431e800307be0d8412d8a930bc2249a004c007192e1f6464f80090dca2ad2004cc9f0012048a007c56d0bc9002e0058003007e32640158009000a009c64f8007001e326c4858c5d168e35a4025402b992a002c0158c99000e15b402f84a0805732546a98c9e804f00bc0038c3d0e0e2a4c64b885b1ded002e64c800b000a00ac3e28017993e1a5c00180070c2607b464b8c8b084220ec19e86a90ade01643a3400b992a002c015890b1932001c0018cb31912327c1d28c8b08421aec027400b807e32640158073205a410471f8edd0016045400b803719ee3d542d780ad193e126c6c080e31e52325472984a513961f645948061011a031c0198c9f0d2e000c1d2902d1e2a3b7464c8fef007e001c71f8c971d92322c210806511b2046447586bb217a033408f906b009a0384059813b0606009a039cb4700e9017e00386e500060f9c30981ed192e385c41d8e97182e08840858cc0809f327c34b8b4718ba000c6b48655077500de64c8c95007e2d1c0158c5d006e038c3ec8c9f0d2e000c003861304b607b464b8c8b084220ec03f833d033a016c3d5865501da02c201bcc3d192a2d1c62e87d9152630ac037893312721d74593402b9936325464c807b000e000c0398037005e093c300861303120c9401585fd191620ec027402b800e326464d825b0056325a01bc07319321a5c0038c9b0312000c309836104b601ec0f68c97191620ec19e83770d4a06741b8805b066600dc54480a100bd01ce64a8d53193d01be414891080bf1be4027405995e2016202dc45508b21184578402781d21edc08882910c3203d486980270ee100fe00386e11932001c2b580070006325c3478c9d192a001c0018c970c36322c3ec8d5315660cf464f85c9007d00ae1b086a5005e2192013c54f2159002e00b800a803728dc0054017822a271a008c003000e0f9c30684e2800f3254003801100563924486801b000a219c00b80030fb2009c1ee8bf88057006c0088005000e2d1401584d31c4a2aa4553828f16f22f2a015c05b1d92325c00d8005000e00444338c9f1c7e3d5464a8003002e0f748168e53193200ac4e58061087e01bc03290bc80b7016c64e40378416280c20084051801004664b80030036005c64a87d9006e327408d8c9f0d122acc1f083db1c0a2ab41ee85231932017c0ea8073002223d41c04073993e1a2411f823d04761f4432a8ec115da147c71a8e6e8023327c34480a1064e20c41ff8010806f1f64559801b000a2d140018d5319863bb464b8c9f17d2351c64c833d0d122a9418985bf006d005e001801719321082038c41f11be036c62b90490e26382c072405f8006108202dc01b14160012022c3eb1b5231ec2864017802e42f4022801b000a001c433800300ca3262022c017217a006c64c8c970006099c19e81d50121009e64f80070f6a) (ReplayFast.packedGroup 6 0x2752036ca930dc23264133806b0012325400a801115d101ae64a8015164a2a7c56a4067806200ca02ec1490969016e3b482fe809b013402d8b3303c6003407d86e5193636e462e805d15ce308c5b38b650fbd017602d804d03c62b9413182650f862ccc64d8c5d0dca03ec6dc891b06ca017452e8c0915262a9c5548c9f12b6243c2188c9d193624f40aa8379115e05e202ec05b009a019c6048ae31526078c572826304ca1f0c37280fb193e256c2a185190c0a02a448d83650f9e345464c848d065a01742648b930b2624d2033c05b009a078c0068b331936317437280fb1b722d5c6114061869a065c2dd869918b1016e02d8c9880bb325428c880900c2030202dc05b193619fc026405b809a01ac033805d00b501ae549800d16ae0202033c00d009a0fe40358c950fe220244af806d114a32740bd8c5d1216269c51a8b270f5e019c0e285fe80cf019c64f406b8cfe326a033c51900c303e4020834d015238a202ec04d181211a45ab80810cfe326a026c009000a003464c804d0f3e1c8464d826903b20cf437285b8809b3264004800d153e00145a380031976326c64a8b25009a00cc64c8c950fb2002465d8c9b0f6a1b9419e800d153e316c0028b4700060f9c31e868f10ce19d46168c9f00ba0214352869b04d613f41b283690dce04dc052842c809b32744fa8ee10d9a01bc64f851508a613345f882d115a1004e54f80128093018464b4013993a0124131803904ca004c5498c9f00120cfc054807d00ee019c34d804f0099019e64e80490072004c03d8c5d1526327c004833f015209a4554807718160234615404d8c7a07b455d8067046101265498c9f00ee002419f8b62802701dc5498c9f001202a419f808f00ee2a4c64f800900720cfc5b18a93193e325c0308371009a327431e81ed01523024131826505022a2c382848d0766197c024852105e60bbc03580131341023e34b82a48027152c62680128093327c0548c9d06e205dc245865f0092032a046ca93193e071434b817b054e15b445c403996ae002419f8a93193e302401c86971cbe00bc31c8c9700b21ff453e403995522a9c03b8a93193e002464e8c0917960a3c64b808d137e326c62e8e4f193e132c64b896d001202a419f807704d2098c74089d7054a122c58285290a420bbc17b806b1c020e9c6fe8051047e313401c889f01e212fc04a8410811b002464b80611526327c64e808d04d2096c64d8c5d00363a047238176811b2a4c64f80771c9e0022045c1cb113900960128c98811300c402a8c2d0d3623f2043c055064630b202bc26700ad020e0548031192e0cf465e869700961f540f2405784d2096c01e802080ab09a412d85ff007b317464d403b87f6327a01cc53d0be500de5ab85ff1ab6390a00ccc2d184a09a435a8c5d0031009646c8c968027164c65340118fea1fc44ea400d801a004464b8015002600c4133833f192a1a1c72b819d11962c240558a93193200f40308c9b090e009464e88a516e600dc26a8052806f004401882670d0e325c72b86e308d2327445288c90d3a2dcc2a080fb03aa22841ab8369067e0674584866b1c6a314445e818f0e4623541138225075a05ba012c99b135d005600889991931004e008803104ce327c7278c96801b003400880310ad1003664c800d004a003464f80110062325407d86e3067e32640f6880113321f5c1338c4706d20fc41f38c9d161a277464b8469002624c400a8a6d0432077c3e1809d04da361c15780c90d0619f403584b5189a215c2898537099e1582012c469193e325c57f86e3002203ec30289dd067e099c623836906ae07b401b8593004a08fc5ef8dfd0e3900de2b580ea804b004419f80fb04ce311c1b483570dc6020c6544015950e325a009c3f107ce00340088c99193e325c19f81ed192a26643eb80fb0dc6200464e8b0d03221f0c13680c9096a202c5dc400d802200c464a80fb0dc60cfc64c81ed100226641338c4706d20d5c60580130b3e0f9c1f88c9d07ee0044018833f1dfe02a413382ab0a32302c344845f01f611e45a78493161a277464b803904d6295c3e1800d008e081c0fc86c702ee1d8463180248027004464a80fb0dc6326433f8c9b13321f5c22f895b086200545ae8577192a1f5c4878c5d193a03b40098ba0804b194c26f40158dc6004407d845f12b610c405485190d12099c5698a07092e1232008c0111931004e2988c9c802300140048003169a00440098aa303ce296c64f83a70a2a1192009c011002a004c3718025193637dc64b40258022042c0be80150026002462d800703da099c64a86e30f6a0ca401d801102161b8c1338c95000e07b41948037004a327201dc3c702ea226c35f8df7192d00de0048c950eba0f22012c00703da1b8c0a380028023001c0088c9d000607b437181468023004464f8a93192a002404387b518b6001c0f682670dc627d45978acb004a0d6448f80fd0119009600480250009004664a8009010e1ed462d80030dc6001c0f68005169a099c22f86890a2a056401d8c950116001c31e80870012316c0f68005169a004404689f515fa136429885f9026e239c01b40118dc6001c31e8003041e07b413383e700120c6402b810d1b7616045698011011100ee64e819513ea2cbc0468ee1153e2b2c57e84cd00aa0d6401d863f02ea05fc0828b770652)) (q (ReplayFast.packedGroup 6 0xe1c5ab80071fe200c47ed8c9b12163d540378f151ca62f040e48f2904d22b3c36e86d1193a01942bf85af1a2200fc1ea8a97005a003c013833f003642b40159041004a317469c8e5f0d36325c76480030116388c727819d006642f4670902b0042002c46f841f000a00646778edd056a377c00e8def1a6a008a018c00713ca326200fc007193600b4007802718ba02745ab801f192d00a664c8783005100ae016800f00563252017c00713aa3262016c02d03da3262016c001000e009c52e8ae48023001c000802714ba0042013cc99000e2a4c00781ed00de327c0548c09067e325c0ce8697148a012c0428d9503ca0a9477a80928047034c02d80b32055003658186f280031f940004007800e3252000c00d000100860068086803f0034044401d801a047200dc00d0241002600687a4800f1f64004800717f2013464b401381ae004a00cc4bb01b5005e6888f1507d6011425d80268017002c59b40159dba044c64b8ec919323b7446c8016800b410401388a91fb600b428d8c97032e3872001c00d192a006402f80770032325c0ce8a93000a01240ea8783069a03ec0218cbb1936317400d8c9d0c86229400e8b5714ba007c6168089010e267434d809d0b3a0d941ab82ad002a014c2d58173117a0f1405d806b172e024c3e882f31a960efc0c180031c7a1ea42b88e38803f317401b401d952600145ae885d013a022200dcc971976326c62e8005003206741a6801b010e2d945b384da8037001464b801b03aa0d344ff8acf1976326c62e804300322a4c00e869b16ae34e200ec005192e03ec0ea834d00da007442e85091299007600a8cc48037006402a8b6516ce136a00ccc9f0106003a00ac00517d2234c00a859c802740b464f849b046d003e64b800f00ce001c64f82671c9d003e0ce8c9f0d2e003c64c8c9f003e001c0378a4300ae282c01c400f800e0064023806f00360d3464f80a90026067434b8059010a01cc52282a5091600740bb8761001e168474a8c9d17d22d74661401f800e01bc64f8e4f04d2392200ece610549006664f800700de067434b801b002602a4042834d00e6016453e87ab1936317400c82a51cc2014464c40199c9e391c06e80190cea3a5200dcb03193e1a5c0ce800700262d7c020834d015201bc07b802f03c2006c28c89e913a204e41d383a300f228ac6298035009d006e64c8c95033a14bc37983d10071006672780a9069a09a43d5803d0041004e64f8453000e327c0378e4f04b6326c62e8269181231fc63b400f80f6006c64d4001801e00140008e49002600040158c948027327c76f8c96800301bc007800516ae00040848103021e24540488c891936004c5ab80010212040c0878091122a01c435a8aa902fa003c002803b006232746258c970192207464c88a5011a05ca009cc9f1a1e325a000c06f001e00c401d800500023224009800f006200ec0028001191232742a08a931ab6325c64d819d1d7e32641b081d51042007c0478a5d006601f40bb86d10dba0eb40114013993e325c0ce8d0f1936326400984d2800301bc64e854116ae09a44858c9b1d7e006400e800100de242c64d85591d7e09a464e854115fe325c1a6819d1a3a32644f281d70e5a273400f83871262318c22780690136165474d401d992e0a3c1e6804d069a2f245108c990c92082400a8c9502620a2469d83ad0ebd006664f8edf192d003e5ab803b003a00ec0188c9d001e2a7c0338e490bd609a402e800f0f3e326c5ab803b0062327464b804d17be006202ecc97009a017428c800680bb1a6c3cf8c9b03422a7c02680071aca01fc64c8063114a0c2200ecc9f152629645bd8c9712262454026801d020e1fea00ec1750bde2e34030401997963bc45e9400f807600c464b804d193a3264004806f015214642298b5700ba22fc4608389001e020464d801d00323bc437b401986e205dc635801880bb0134145404f809e05da01dcc9714a63264018819d002500c664b8095001232540188b9d193e0d3405480990076326464a8b29012a2e7464f8be700120edc01880a9192e0d3462e890b134e1f3c34b81d512ae123406a87fd0f56017464f80a9192e0d340ce8ad711aa314c0c1809681331eac64d409786be28ba01dcc95165202545ce8c9f17ce00241db8c97069a067401d8c99101e075431c409596422a7c5818af4803f0d3411e878080072c4400f8002810f2a4c037808680ab099c02a407380de01ca049c33f11b9024662e864e811f096c3e440838106001200dc01b000d012e037804a811b098c4f9408580de1f52019c06f0ea100c6018803280fb01bc051407b80de39fa01fc03f013d01d6467877b190501be018803280db001401882651cad01ae1cb85b080bb326c64a87a900ba1cca030cbdf17a5014664b87d100a1003e054807500c2326a006c26700ce003c003800d193e393c64b4015992e011c104400d801a3252008c9d5193100360068a93002a2412006ca930fe20034437400f992a004464f800d001d004664a801100d601dc054833f04ce232c64b406b801200341734011992a326403b86e104ce01ac004833f13aa03dc079806f002201b45948f131939004664c807700d60024037845704ce1a2437089d501ee03cc64a801101520cfc7898073193a0e741db87ce80df326400a8c9f0dc2099c035800906ea) (ReplayFast.packedGroup 3 0xc99000e000c0008361000a1cfc0ea8c96800b001464f83750006000464c8cbb192d0016001800700de0cfc054825b1aa2325a001c003192a009c0064003800e00b40078c9b000603ec5ba8010800700b4001800f004e2c7464a400396ae001c00180311fb63fc464e801f0056410464d890b1eaa09a4016800f01f601bc78a8e5317820724013833f004a3174794801b005e002485686d10dba1a6c0028003003e00a2002d0bd19323b7464b8ec9039600545008e4f033a00cc6ef889d19ee01d446f8e2320560084005848f002e107c6778c571a22004c82482b5003a091c02d4003993232741f683b30a82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408088008002400000050002000000000000020008000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408088008002400000050002000000000000020008000000820000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408088008002400000050002000000000000020008000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 87, 101, 157, 172, 174, 202, 205, 219, 231, 235, 243, 250] 0x408088008002400000050002000000000000020008000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

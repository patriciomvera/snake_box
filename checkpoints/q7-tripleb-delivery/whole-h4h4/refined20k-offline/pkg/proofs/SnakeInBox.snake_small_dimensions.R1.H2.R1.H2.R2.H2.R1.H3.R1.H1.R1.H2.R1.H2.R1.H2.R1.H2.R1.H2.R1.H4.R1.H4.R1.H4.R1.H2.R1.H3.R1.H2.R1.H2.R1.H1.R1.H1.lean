import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac32863)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622bc568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0xfe17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021e42c839) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc35867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c678c7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1b432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0x1021842f821) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021e43a869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcdd94242)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x104a07) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc217c2d81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd8daa248)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x2022043f87d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678cb)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x4f01e)) (.fork (leaf 0x16a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1ec3983b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a859)) (.fork (leaf 0xde1ac2582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc4087f)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1a625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0xea19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10d1c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1161ed)) (.fork (leaf 0x1021e43a839) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1da1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xced96242)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12689c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1cc32863)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15626c45883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101d1)) (.fork (leaf 0xda1a432845) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac3184b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x10218428821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4e01c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f44087d)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e859) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467851)) (.fork (leaf 0xda19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xbe15c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021e43a859) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1942682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xce595242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021f43d875) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c440871)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e88c)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c4f89b)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235464859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xea1942a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x16626c49883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1b22844c889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x110a1f)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x116a2b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f897) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd219c32863)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdedb624c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9672381d31c910d7e4f889d086b73b1c1ad40e794ea0aec073435d8f9e29e20ebc1d71da10d6e0eb8ece86830d0453d43598e221bdc1694357850a2b4c140434187862b9c1e2433f93e2272219cc76f0ecd0cde3b7877315110c6e0ea831a866739e42768e7a8637148427285410ac90c5e75d85b11d79075e76581d71d990c5615e8a168627292454443118f461e840d9430f8e2e2742186ca790f9e2cb43e3430b8ebe2c843b0430994ee1d245908746860f12fc57384c0860b137457684de85e722ec4a4893285bf230c0d942dd8f3e29f216dc2bb05150b66190831b0361024e049867d14f50b5e25d84c3012e13a40de42b5865a0ad216aca79149e1f12169c1c90f361b8c37042d194fa1e6c167ca2f14310b360e486e30e3a1b82165c3fd07f206f2164c00913e6291453342c7945e28cc1df42c5943a29f2161ca73011e0a5c06842bd930626140d942b791fe0ada15cc939126e2a2215bc90303810ad619281b0856719f453980d5056303c407981bc855f10cc53942a9873e0e6c0d8429d94e610ec04280cc85130ddc1be81bc84ff3bb477e420f841e355a13ac20f1aa909ce1078d5284e3083c6a8426b841e353a0efc1df18d9099e0ef8c6a84c7077c634426183be319a128c1df18c907be0f78c5e849f07bc62e424d83de316a125c1ef18b109260f78c5683e307c4620424783e230fa122c1f11879090e0f88c3a848307c461c420984122f9a11fc20917c908f61048be2847708245f0411182222f220f9c1f3177108e60f98bb683f307e45d541e983f22ea20f2cb9b03ca07a45c6423783ca2e2211ac92d166624c2119c8bb129224aa118c76916261d9a117c6ad0ff508b6539803f019908ae1d481b084531db4374874e844f1b5436b8a88842f039c53a420f9a9600046a6420b930e26240d94029869200a41a841fb8d2229e20f8cc35039230da0f7cc5318aa07ae37e8a7883cf310c55d8c4483c731bc638816b82d61c6453b41df98c2073c631400b97d6002c0f68209183a077c5ec8be717ee002c60f8bfd180d077e6078c0d179e2ac45e8400b8416083c1048be903da2f6c0fd8bcd03e62efc0f881e303ce07ac0f781df00163bec77c8b4e8017002c5ae41df83be2daa0f7c1ef16e907ae0f58b8283cf079c5c941e383c62e8a0f8c1f11761083e5f58bfa84172ff460541e583ca2ddc0e18b7883cb07945bd420997ba07345ef41ed822207ec5e541118412082c0f681e903ca2e745cf8b9717162e345c38b7b02222de2105c1f9175908260f98bba83f707ec0fc81f1175d07ee0f98bbc83f32e940018ba683e72ecc0e28bb483e3078c0f68ba083c7079c0f18b9083cf07ac0f38b8083d707bc0f58b7283df07bc0f88ef91dee2d320f8c00b16b507be0ef8b6883db078c0f48b8e83c7079c0f18b7e83cf07ac0f38b7083d707ac0f68ef71dea2d2a0f6c00b16b107ae0ef8b6683d3078c0f28b7c83c7079c0f18b6e83cf079c0f48ef51de62d220f4c00b16ad079e0ef8b6483cb078c5b681e503ce3bc47778b4483cf002c5a941e583be2d820f1c1e303ca3bcc7788b4683cb002c5aa41e396c6077e5378b5e801729ac5a8400980122c3400541d980122c2c00541d780122c2400541d580122c1c00541d380122bf4005400780122b840054005800a2a6400341cf800a2a5c00341cd800a2a540034003800a2a4c003400180022a4400141c980022a3c00141c580022a3400141c380022a2c00141c194e229b454241bd94de29ac54141b394da29c454041b194d629bc53f41ad94c6002a0d4ca610015067e500800a83332594005418992c6002a0c3c961001506164368006830721a4003418190c6001a0bfc831001505e6386800682e31c2c00341558e12001a0a9c707000d05463828006829f1a7c003414d8d3a001a0a5c69b000d052634c8006828f1a5400341458d26001a0a1c671000505063378002827f19b4001413d8cce001a09cc665000d04de331800682671984003412f8cba001a096c643000504563208002822718fc00141118c7a000a087c0070c760012086c0070c720012084c0070c6e0012083c0070c6a0012081c0070c660012080c0070c62001207ec0030c5e000207dc0030c5a0002077c0030c56000206fc0030c52000206dc0030c4e000206cc0030c4a0002065c611001103263078008818f181c00440c58bb60022061c5d7001103062388008817f119400440bb862e001205cc315000902de1898004816b0c4400240b3861e0012058c30d000902be1838004815b0b7c00040ab85ba0002054c2d70001029e16a800081470b4c00040a182aa001204ec1530009026e0a88004812f053c002408d829a0012040c14b000901e60a4800480ef051c0024075828a0012039c143000901c605d800480db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e055800480bb02a4002405b80f2000202cc0770001015e03a800080a701cc000404b80da0012022c06b000900ae03480048053019c002402780ca0012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x362a107c20f049a12a469d424d88c23522125c275049612a469c424b88c2351a121c273048612a469b424388c2351211dc271047612a469a423b88c2350a11cc23904c607e4625824c8473078c63b4237846e09841258243189108de0f18c7483d308ec20d8447047207a411b84628aff00fc539457d92f61b9c3cd854288bf38c4717845f1c5e10f4718445f927629ea067c95d08be29d2066ca73007a033c0668347154a0fd2252ce0b1c1a0f9c252457b82d2119a248c1c50cee19ca0ecc1d914c901ee0e2808300f511fe5168a33145e12442614117839211f408f811687cb28b423f403b94ee00ec1f243ab89d60eaa1ecc3d914f915e60e4816f0276045a004c00914cd08a61148a76865f0c9c19782328aef29f4516897914310fc63bd81cb1846308436984ad020a29ca1f6c3ef15da0fc2043c1c5013e0e5c0ee808680bf017c03683ec8aeb0fcc55783ec8ae724b458b893283230a0c5648286831f29dc0c78ab7032115c6417800913f2256c5334359930a0d6205ec1cd017915be3e68a788adb1f2453c456b8f9629e2003c00710650efe1df8a7a8ad3000441e456783b2182a068c0d114e515960e686a28ac7237453d42c9929e0b22170c00105c1158646f8a7a88eb072408b43bd877a29ea1e0c3c114f50f0e1e18a7a878f0f1c53d41d383a611d21e2c3c514f515660e7870e8aaf071403d40d581aa29ca2aac0cd14e5154e0678a7281a7034c5394551838600b218cc0050631055e0e78156832b065453b4547831e29da037c00300dd062e0c58a768a8b064453b4193832629da2a1c1c90dc114fe3a68a768a6b0764532452f943a29f2296c00914cd149650b8a7c8a47287c53e4521943629f228bca1914f903960728a748a271b2453a4509838a19ca279c6c314e913be3628a74848b1b1c53a423d89de13cc54341f9848a08f46158c2d184630845fe8a7301f230346098c0117d607e211ec23d17fa30045f581f8831b063453b450199461dd465244fd87220b2c1e444f9890a06c2271c0090bf2184a074c0e914e9137648589111511135602281bc88c7118c5cc4317862e3b02269c3171d7d08f611e8c18888f111c5e2441b88362f4a267c03b00960d2a195c327065627c44e2431393a6275c18944cd84422af411244cb9b760dfc6de44c599ea1f6c67b44b59c16241470644b199ea1f7467b44af8cb227943af40b1869202c41a544ad8f0607440e084ab800a06f2254cd31058234ba252c90d1511126653e89bd1431125e0668a72892b0c04270449386a22a741a642af855e08b2248c2ef14f5122e4ea8404891329ec1658a7b072210b41e34487903229e2240ca29144a2a2223fca2f146629ec17784ba88f329f41898a89144a286a239c9f107962712238c2ef0b5e12ea237c2eb09d212fa236c67d08d729cc06a8a9d01a10b5653c868f05a911a638e872303650b061608a79105a29d2233c2990505119634786c287bf1bec3af42178e621ccc0d941f18aba0f7a0f7c1c30c8907b639687270365079e53c86f30faa1f220efc8b1115a06ca076ca75042e2abc0764111925e2cdc495400b83ce11940ef81ef03e631440f8800b17d604445f98bfd1809002e5fe81ed180e306c0058c3288cb078c63d41e7991e32342328c7d03ce31fa232c1f3189a093c133824783c631e20f9c24708ca08f460d81f303da3022232cc31047a305c6068c0f185e308c55a8c20847b07cc5fe8c0483f307945f741f383ca04445fa41e5847a119423381f303f2118c0f24467888e2f1a232c41b17a9118e5ca865b172d118669e80071a7d11666bb80051af1115e6c2887f1b0d114e2298a751c7a117c71d44539c76257471e444b9d2614f474a4317862e29f211fcedd03b23b7a104cee500123b9a0f6c11117f2082420d81ed17b1044611f844b088e0442225c41b17ad111e5e08a7301222f0a21fcd6b060635a2218c47705ad097e67a825f19ed10a653e8311083b0b7c50b441b979e02945e84087810e01ea208c1c1039a06f2206ca7d145a1e4450e440780020c8c17282e0880b273459a89c687ff25cc4ea89ca829b29e453a86830d8a05343e543f78ec6054409e81c0829f29ec1fb8b3911c1052653a8149029e1b121fbc8d914f505463af81510ec50fd61c7838503790f9e7058e0d06d2244c53d43e583a2062a1f1ca7d142e2ce450e422b874a08aa1f0c9c7164a273a1efc30109ad0f563a58a7680530d4401484c3097602e41ea43db856200e406743d9945625b450f43d5812e06f21e8c801100a29cc53b803d019d0f3615881bd0072035a1e5c87110ee06ca1dbc52b090612ea0d6c47b097a066627484eb037905fe0cc817f035a2a221dac5250a5e2a1a0a3ca750d8e051c36143b391b629ea1d8c9d905de0d221d7c08f01990eb648789150381088e23f89c4843f087c55382228757049418343a789d6049425f43a389d6049426043a185f213a41cfc4e11582136a1cec945129e2a221cdc8c50d5e24aa16fc8c505bd00be0178a72862f3aec75e8317146229ea1b8c54d06e10e563b38b0f0ec90dee4c0897f03650de66548cbe86e7254449a437186020dd21b7cb110d9503ae0758a7486db238c53d4313947e0c4a1b5ca75057603b20eacea503aa3a9a1b4ce0b07fe38320fdc8251052085a052c0a503f629d21b3cddf1be5)) (q (ReplayFast.packedGroup 6 0x29dc23489c88dab27c432c88868d9b00d42a8415382a61d82365c199060901f604a807c8d931b443678a888217051408546c7853205a4142409d89ae137c17c809d03791b163b686ef04611b0e3b681c08d171dbc3b14237846e27720a5c08f0d1505160a5814509dd1afe7378e7c8d7b04d427583048d7733d43ef8cf68d7337fc70941e597fa079235bc08b0bc508fe19483230cd107a611f803f03d11ad66cd8dae80bf328c3c38ca4804f03442aa805f004e06f2359c9c30a2d1a8e06880270aa91a8653d808b07fa0d020dfcca3037e329234fce0b081e383234eca77037a178c01b81948d37136c57584de8d3302240cc43d587aa14fa34bc5d10a411a566658cd28d2729e4377876702e20d72348ca790dde15bc0b887668d1704a410e468585760a1233eccf50fc233da1d6ce0b075a383233bc9b30a2d19ce09484c08ce327b4004466f85fe135a336c2ad057e190a335c2ad050919a60ed81dd0361199e4458b2f1119199614c815b0509198e6ac82f11ab5190e27386428cc30ac42a9464d8fa6193232fc65914e9042e0a485608127024c2aa410598463084082810b0379197617f839e8c9f29d415d80e48c9b1f6454441339c06385a03ec07d0aad041e083810102660fda140c2bb02ea0a02324c84f1121191e4e989d715110f5658c83d48c8b27bc296464389ca2a1a320c7d7038118fe3888715036518f66698ce88c7718e4597865113e2223231cc65113e2222a31bc7d70ad518d61408ac7050d18ce53c86ef0faa15ba318c68b0a1118be38b872f08ce29da316c89d11362a22315c531007a0d22314c5d10a49189e052809f09e5189618188f507d1188e40086218e261fea0caca770a8e2ae40ca461f94f60bb41fc83c68c3b05ec0be822a8c3727dc1ef46198e521c940d9461782ca06c230ac451084d184e4f287730ec51846443888b03020fda307c47d08f606c2306c031075d182e4c58a7c8c131cac303c9f113890d3e1a58ae5069d181640087210ff516c62d885208c0328b428b448994f60bbc25d84c3012e12222ffc5b10a2d13e624184f8875f29cc15083ae8bfb04a429d82ef08e22bfc25c42e385c60b822fdc03102ba15422fbc2ff05c117d640d8a788be729cc15080830aa917c601a85dc8bdf0b9c17045e9836e06ec16545e794ee14ec09485e583162b140c645e3836e06ec0de45e1811e0efa2efc451084d1776177853b0691122e390848a8bb729f451589730a2d176619d833d0361175e4bc897b0365175643e892a887b24ec21e8a7a8ba724ec5398531007a0d2a2e7c4e70b7613822e6ca7301aa2aa42a9459181160342139ce571c6609ca2c7ce0f1c4116366f38e008b17379c6fd45899b82375a2c3cd971b5511866cb8db088af118422b458599f6343a2c1ccfb1a290e161c28ce48b03333c67244ad999e33aa128c251197d078e0f18c9a8953320c64d446383c6325222ccc83192910fe13585911c2109ae135858f1bf909ae135858d1bd109ae126858b1bb1093611d84a91b8508ee11d84591b5908ee21f823b049a09ac6b0443f887e366211dc44b04761624693444b8822161c688441187b6161467e43db870a160c6734385870a1604668438584a2118c660425184920944655424983c6092464b41e38482078c642404f803a006c1ed8a72805b003c00681c3009e0b640164317871e226444f8385082109fe3bd81cb095908de4af894083cb07946098237089630a2120c1e5048209fc60a41d583aa0c5a2c9c593062d172e73a8e848b8f39dc74145c59cea3a0a2e1ce5d1cd5170672e8e688b7f38ac20d45bd9c0e38722dcce091c3516de7038e1a8b6b377c6fa45ab9b6e37322d4cdb91b9916966db8dce8b4736e46e745a184e2368a107cd1b041d167e68e820e8b3b33c4683459b99e634222ccccc719b5002e0058cb68b2f002c65a41e58b2e07945f8459797da300a104ced50411099e7698208849f3b5476c42479da63b620f9c1f3193d08e60f98c9c801707cc0058ca083f308e464341f38b2e091c133824f03f207cc62745978472322a2cac2391911082676b820883af3b240eb43179d6e0c5a269ceb309a5075674881d48b273a3c0ea44479d1a111a229ce8b088d106e71c841a84eb38dc13a43659c6a0d942298e4086cb0d9472645919bf2163e6f2858d9baa162e6df84a99b52116621f8d9484e3359c13842639aca098a130cd6304c1115e6af824c887f09ac22b84591aba10fc6b6445988b235ea22bc4571b11083e696820e849734ac12542439a52090a230cd25047509ae2c4826b08c2348c2548d3288c311846a045899a1a161e67c858599c6160e6668581997a118e6538251992609260f18c808483309c11b41e38896078c1288249188e309412041e383c631ca225cc1104ff2fb45ff41e9970e07a211fcb8503d1082613f8209047e3b8a104c2091dd509fe13f844b047e3b82225c2091dd107560ea8ea308963a6a0eac1d51d59111e2238ea108963a62223c1d51d55106e20d84531c89106e1b28e5084eb09d42298e4284eb0d94727427384e6114c71f427386ca392a138c27104e610fc6ba427388b2360a138c4571b21098e1318271087e35ca138c4591b01098e22b8d8e84c30984131843f1ae1098e22c8d7e84c3115c6c6424d849a098421f8d6e84c311646be424d88ae) (ReplayFast.packedGroup 6 0x170a2cdc59b19da337a2e1ca7d0a2e2cb429145c18d4a1aa41054579824215e220dc41b0b85098620d85c08487090c1304239847232c23e1c1f31965170e3e185c286cb1f0c733427186ca383c712426384c6198c1388da48f8b098c6d0478184c6367a1b2c3650f8909d671482748efb0da453d83ad0f021df425242a5854a29ca468ca7d03c2200a465c2970cd20a1a36bc5290dad178653d85af0bc100264f78008905b16cc41645978542165a317c72b0c5d18962e88624918f14a429d853d14ee1c8420245ef88f60bfc2f742cd81fa0b320aec04d02b90b8e192848d05c518c645e86308f2722641fa889f04a1101e23d83a505fe101a38dc7930dc61c6c2a144a98b2a12a2460ca7301e20b0a2c8c59114e522fe3ce879b117321f443d81b2915b292c29148ab945e1482453ca4f0a412296246848f0361228e3cb8516914328ac53e489d9c4e09d2168ca7d13120b4244dc6590ebd01460288550912329f443e88838416149243cc87914f9220632b861090f322a451787910dd521c64be8a7c90db1dc43b24535946e14d2435c2cd03651e3653a804d06d5115622a8426859b03bc06d878d05991bb653a80e9154203aa22fc45f0b8105760ae86ec84430e241c68a8680c3092439a8379037e324202ec05d00c20882434ca73011211aa433ce1310cb1f14711836481cf29d402a80e690c701a4038822080cb019403582208d871dc4361486190361fea42fc021003e0414539485d90e62544495438d9b760e346de43899b7a0e246dd485b9b762bcc6de458f8b1e09ca42bc9510cb2222a324c9490c9113ce53a895109e521562b58b1b0ad921460b1816703611e663cc8a72909b07b44e240b7816e06f2425ca7919be13146748cfe848329cc5fe824080db01b41f64849806e06ec0cb4009905e0022306ca73085e183453948478eda1bbc3b347e3917222f40d944b199ea33dc25887e3151121160be800d065a00cc41f484380660d22218c5af05da10c211ec0f501ee08f415848419a0a337c674483f8aa206c235dc6bb0cfa070241eca770532151a1a6c34d15c60d2a41dc09f0aad133e05884cf037920e67138e7104ea20de3e18e64906b2b8c1e144df8a9e137a419c6b10d5e06ca418ca7b078e2aa41e0482d94f610ec04783c281230244539482394ee14c44114829800610240de4823807a0632410c0390e512076090821c816702cc05b849280530bbc014481785420872184c03f0611204601c81bc901f1ac416f48059b4e371c6c985868c631a9c3184803949a14923faca7501e2026407447f18aaa01942a946c78c061b1a345c8170d151fbe1c8844d0de51fb66518ca5039607440de42c785de0b1a3f5c2ef0a520d223f4c18d0102151a046c21d011a08823f3c1eb0df6136a3f2c65904891f8607a80f7150d046608c87dd826211d2171c39305fe0b8a05dc0bb03791f6640f86228fa721cc23147cf8a5211c23e6c4e905d612e23e5c06b00ca086a3a9ca77025200d601a85bf82ce063218aca7d149a0c52120c1e504821bf460643bd94f616fc1de474794f6023c3a985af0b7f2bd41df446392a21ab44954413887a033c209893284a3073c0e041e98e72324453981e917fa118c1bc870f04a1117e22f85be84e71d1c22f827286cb117c1b245958e72165222bc66308ad0986331826088231ce439984111a29098e33182628b43198c2d042398e7208e20fcc73903f1078e399873903c507ce39c81f284771ce4331873304750e1639c873307090f6e39c873307b509ae39986630e7209aa126c7330e72198c1268dd68f931ccc39c846288971ce4399844a8f8f1ccc39c84111a1d1cd639c873304a1092639c87330491090639c87330481079639c873303c9166600585988b271cd42c941d58e6a0752223c735088d114e39a84528b871d1c2e145c18e8e170213ac45f04e9106e22f8e2d08351f163a38e588f871d1c72d47c194e603cc01b80d48f7b141c29e89c88f6f1a9c462892a8f6b05bc0b981b08f5f29cc21986a28f5306f40cc82eb09791e9e0bd817d03611e9653b829902d206323ccc0d3153603423cac8b5116e06ca3c3ca77007a0a842f343179b760c5c6de478594e610cc3bfc0330aa91dae019834e8ec333d412e8cf68eb7100c2058a868eab0c8c19481b08ea729ec04785af07791d4653e879f149e14923a7c29703211d363998739049214041bc474b811e02441d9472994e6154c55380d28b2f04a42cb43af94e600f421d83ae829716bc0a54597807a14ec0cb400b8e72165c3a58c910e921ca4005474b8472002a3a4c1bf18f91d1e729860b1ca91ce6621812b18891cd64f88e9c8e6707a4539472983f207ca392c6a70d121422332c2bb0cc91c7e0b487198a9a147a388ca73053200c42aa470f8a0231fa386c3010e17153426b470994ee00c4295812903191c1e0b386ec8abf157c2a789c88887110c21347058d42187c0de4703949a25f45104701836607b4355865303dd1bfe17c83f90ae91bf661180f918411bce21784268de30c0422683f286f71a9c35581b2859b06cc1bd86f905991bb601885508dd729f452785208c6f293c2e883f2830b29e43418636830706140c185628dcf27c432c81ed0c21010e01780430aa11b962a7851e8ce3292433846e19386149236fc17505760d5a36bc53b0a7a))) (q (q (ReplayFast.packedGroup 6 0x1aea3bdcca3194a1fb40e6877a90973354425475394ee0a543a94035806a29da425ccdf109633a44db4a0b9a26090a504c37919aa33a205dc3f300c602ea503ca7d0f360b3a502c87307c10bee2d68a8685c30bec170444b8896115a501c09f01c9280640c86c48d331ca453980370d321e624ffc3030fcd27f644c8648853f0a7c2a349f981321bb24fac65503dd1c0e5178702805b00cc0164551806615424f9c833125927b615c893493cf10d42b349e58b0e16224f1c29b0882159a4efc4330691228e539849308d602e4158458f94fa28bc451439d85720e7212eccf504ba33da139cb1b0ec509ae139826b1bee12d42c745239476148a468c8d114f12776090847493b3288c290499d8dea150a4ccc8190ff523ee40988270c8d1f0e64887c2912f07843cf82950505041e08386388f871f243e148298d3e06f4204ce0b081238323e1c3790e1e01821cec39d12691e0e7058e0d0d3e20a41d6477b8ef61e0c0e0473999ea096467b4137823a11d2097c12f026e1d8a399c1cd038105c6094843e82a705c40a940418f222934290402f805e0102335c12b0325198e44c81c085570aac1424291852219aa269c7d70faa193444b81c086b7134c1ad443f8b6628ac25d406193322fac030427391f62fac4cc87c304e6198c3998739087e38820f4cbeb133207a23a6c99917d61d322c4c8fb0b1110465f58999082116d647d85b486cf23ec1b341e397d6078a1c2cbeb13320e121edcbeb13320f6a135c8fb13322fac3e1826a8f932fac3e4444b97d6266422547c797d626643e3473597d6266439a424997d609220f2cbeb03c90de64cc83788b3326642cc400b9332002c6638cdc83af26740eb435b933a0d6a4e7c8fb1bb5272e4cc8cc4937f2664661409591f6377203fc09500fe155a289c5b30a2d0dbe1b78512808301042a846418faa1902126c9570da908ee4cc88fb17d608ec2c4899f049926ee30586e4936f34046658580925324a4515808f14f526d653e88af0bb526c632c81470c2126be4fd854f1389095612a8a86935b19644f887628b07160c121411f94ee00f408f49ab94fa28b4451411f94ee047c0c6c53b031926a6090892e916722cc45783c48fcb29d44a887e4934f206c3c586048137026c11249a5828e25824d1c53b068d268653e88af1155267e42d8da6933b3b0c2e88ec4908333bc420499b83d617444d2869a8fb729f42d985ff1686148212ec7db14f1096612e82590379266665c81e11975264606d86571321265e2618abd097d265601581bc931f20dc738486f90de21d40d948438876210a30bc43b131d05b60b686169327161422b498f80720d4a25cc2ef0971254e539808b08761e6236ec43b131d1b6e6118c210dba1b6c544464592a619123f1cbeb14ea303c37e82488ad306cc3f1856893230f2c333424197d609020efc1df0ae519ce3c08db28ac714ac33943878122023c2b140ff81fe0e1c0e9498f94f60bbc3a3490f85d611bc55e84c28b7f29dc01885be84a310244878250931b06f417682d692bf29cc079895e807700ec0de43f59b760fd46de498b848633fc68949799b761e4c6de43e193e223d44e2872f07c214f44bc4985872606c24c0c37b10b925fe1f48af507d525ae4b5852492f329dc14a8a73007a04a40c6497785961bfc1f78099037925d608f84ba80d30efc03483c684871f0c12144578f86115a125c7c30495167e3e1859e841f1f0c107423b8f8608ea126c7c3049925c652787910a49198653987e90cc125be53d8a2f076525ae594852292d329ec0de82cb05d20f124b3c1b1023e259a128c2510379259e3078199060d259621e88730ae629cc457843b14f5258e02685508d6f0f1c1e182e90d6d25864a8861092bf29cc01b85cc909b27c442648b3873222cc53d406387e6018c1f4495d8ba214ba4adc42d0722109a167ca7d115e0b3a475c0fd01de19644754955824e13ac2604943896a37da34acd031082131434a49418d3e0eb40018198927f29f43cf8a490a4124be2d7821c925316cc516821c90db10f4219843b125a22bc53d46938ca221b2348ca790d262c54348488190ea22023c4cca30f1232920a8c659103e0542491cdbb113e36f2403c8750cae221a3ffc7ff100e2a2248ec6510ee21d8a315c43d0c55246600281c08fb31e5c3ec491780ca21a2489c08901ad2446385854d00f301e4270476d812e130a29fc76d0a7d241643e89048f371e6c3ce81b292170b0414345598dd21f543b685588c77041c31d490994e60a5c483ca7301e221a2381c7910e050bce43982f2920b1aac46e490394fa238c29249018b6614ba47fc45107d1237e53e897311bd1f0e69082a51a3d07ce3e181f311fa32620f9c1f3196123f66518ca5159e324247dcdd31ba20e644598a7a8db31b4c36c81c08beb0b041ab85f491f329cc14b87f091ef109c21a842b150d218e539843b007a125a02ec86300ba02f247ac9cf16462712479c60302ea0a320f8c1f10aba0c0457f84d8837f31fc2548a77195a32bc0df8c9108b123c653d893b0ac123be14a88ed8cd20a0a475c1ed0ebd0f7e32c83de91d32194473ce131c2a12d46fb858a91cb27c418748e3873222bc53d48e1852e0a0a1efc82507bd237e45786a491bb22ec4a6892a91b733d412c8cf691b321ec43e83108d5327ac18746a59456) (ReplayFast.packedGroup 6 0x2b6e53d82ef0bc12b660458199132d2b5e07885908e3f11dc30183350e3d2b3e4be8ace95ab1ab44a8811095a7275401e8a7695a3021441d43c794ee14c434040b78f0a06c2034c069016e0f1a515ca2b138d2b3e4f4887311e92b1e2d9852e958b0d5428081be9437324453b8c7d0a02286a03cc07909ad2b0e2a0854b0fc12b063d18724858b29f43c88a4d05892a6e54d81bc957f0c044884abd837a0bac16b4abb94e600e407985529573212c50544df837a066426f48659c2a219255bca73087600cc24b4aa5915e29ec1768aa4956b29d40d8804d01d917a604587988b6b17a42da49a594ea03c44d24ab3813e155a52bc15d14ae06c21dbc129076d20d6539843b0fe1077e45c81de80a31ed402843c194f620d41e0457599a629e4677869480e325244398859110d019e038806707810e4e1c982ff0ae902f61fe809901e202f21e4c2ef07912ac6226830100c5212e120859519320d5442541b9837229da4e3ca7d115e145a2c1c9d5138d0f6e1ed858293f329d407889f88327064c53b4aad8106205a555ca75181e1bf43e44aa988ee06642b14437886e29ca553ca7d05be145a3f6c7ed0a0229da360c0a50d820392401ca7d0f3e200a4cac79f0a4906560ca87e91329119e0f0879708cd2a9647183f910612a8e1658830954307743a7470983c21d3a109ca7705421c22100c21304020a0a54fca73011e0a8443142438482165464c835508b20de44258ccb0486337a38fc52b0e3d2a760f5830309ad041646d81049537066417b84e08bd7049c27584bc89f729f451584fa87e306644cb40d581060352151c5270bd60a8c1f848178252205a27dc5d70a2d13de27b84fb0fc11db63b684ba80bb022402e49a78d5a269a170c3a505c12a6653982a114dd2a5e1b385b6836b057c2f181b4952b29f43cb82ce94a729f45158a52914f29f43cf88a6952705d4301851e915729f43cb88aa9523025c10d4a8f93a6274235fc95110de044212dce6d06661afa12bc25b04ae06f20e9c0f703a5137e09a84de951b12a428083549517049c10f80a109811a6e09a84eb0d35248e158846a8d77113421345a59b4e16ac2d28dbb1b7a248c6d988990f021aec542ccff04952a0e30589c4950300f421985528ad71a3c2b547e394e62ff43f1469d8036006400e869c94ab372404a489584be0e1426289928d031a0453b4331915e29f2170c33105c109fe33e876104fd134e44a84d2885710ac32147a594ee14ac09487a4929704041d64635858218d2126c853049914b64a58a55104e14b252cc2950cd20a0a32fc65f09e5294e2eb85c280071aec001873893cf196c13346d38da615921f8c5ad13cd082653a8c0d07e1075e0eb82088c7306644cd413d8c72194409e49a5813203aa221c42b0885160e2c18a590485227e32c814682a7054c2b743738d5a0dca3bcce1304e9199e53a881f12a226921aec7c51b65059653c86ef0faa0d7209bc165026d04f609e87648c67194444f866684cf294c53a4247848e099a097c12f03810d761ae8b150c651dde3bb87791511296e14c815b14b529fe0f2845894e337244e54a6f807a10cc2aa48e98b1a23a2529c09f01d521163a5821c8d6f381470b4457808e066212fcccb19be115a12accf519ee097c12a427f84fe328a2daca7b08761ada2bcc47d03b615e22cfc011001e2112131c59f04c5083e10782628b43167c2d0424f841e16820ebc1d7049d091e0eb8246812b02542da4a03812a37c24e5c0951bdd08e611c89ca83e707cc4e5424b9a32092a4dfccaf137d13f621784fc8e0322e43804991940629d2020c04114f922c606c8990905f1ab43ec44318042007421847c788ee057c29586e48f1f22c43c74645905e19122f7c3930bdd04166118c2114a6041222bc7c708ad29b643989c494d720643c587fa882333fc2c142438822090a534c3790959299e4a488068d731ae413a454592be0b2a0c9c193153615120dfc1bf137d273e6e389ce94cb0ac43764a518c16163a08fca770532058c08f49999b362942063c72b1331031606380c5150d298e53b829902b60e8434e4a618eaa1b3252fca770a760a6451b811f0ea929764a886d4876716cc1d948eb904a23aa070c45101c20fa21f8c37907e23292261c4c3157212f24a2c937128a24ca52dc2bb051929662628ce087e331fc1f88a768b0b161422b4a57810a20ea529c0050db10a7e4398a32837306e414f4585942a1612331cdbb1b7a248c331485b94ee0a640c64805939e216c4024a519b5e287a522c2ad148719a41464539825214e42d684ba9483013411548eb8dea23aa51ec0750d35063653b803d031928ee29e899687e30de403083f119451a6653984eb047a1a6201aca770a7600d251ccd170495103e3ad83ea84a3103c1284a37807a277a51ac07509b50f86439897307c102de02580b686ab32b44df434986aa0d22519c9c9167a2712518c669026d1a9653e89730d49289604c840f07d509fe13f8ca48f1f19e43c74a1f9b8a273a41eca7d145e1e7428b4681807a20f21aac355068d12463408490943b29d434e82b113f1286e22c837889fb023c27e478f8f1e1c9250cc3770631285e1bc8cd4942b0de42c043df88a20f7c53a4a139c16383434f82508b13161c4bc8588942336746d74251922a0942507cdc5139e37aa4dbc739000a)) (q (ReplayFast.packedGroup 6 0x29ea449ca5d13e2060442b462199320d522f2c47d0df1135640c862085d3008c00e82e8886b154c05884d4839729dc2f2818b039626b2215c435085506562a987f1032921864fd889a8f771d8c3dd876490b320cc119484b93e221cc4e4472d863e1cb2418cced1a051566377855888cb29d441284648ff327c444d47f7901a1fea2ebc7890bad1fce49c8937066d1eae21d8a7b087a22bc49842e985960ba450c434b869629f210bc2170f551f7643986088287050c53e47ab93d229b203ac075032d0dfe439837e8e6729dc094818c878329ec16583c08ccf1964333472d8a521c6237cc11b0fb9187e29486e48bef14f429489cc8bbb10ec01e85dc8b6b29ec1c8861e857b0af41a544a78bee129c32e44f58b661a5a278c87315a908f643e81ee82a308f427884f50fc104be0a8812e848b29d440f86ad0cbd04e60a38245027207022a3c5b50a8d1bde31f899c8dbb29ec2d982ef0779097612e89928833106421e85728d031b7453d414994ea19640a4466b82760c1231bc66911c117a63b8864b0ec9014601980508baf017c39987ec8adf29d432c8957104a1a3c27745698f3e21822b3c87b10fa281a26ac7f109aa0d3a2a2c29b0acd13ee0d988530ad1050e4b98142898729cc078895288ab29dc0ad868087ab29dc38b86c307a90eae160881905090e6653e88b509f5096619e802e828728b457440a38756130a03cc5b3114d0136539825908ee153c35e80a3009a1f1c43f87f700f2050c35686af0d6229d415d82770c5207261058a7c828729ec01080190d5a29d44fc84130bd101e612c80a314f60e6453e8143053211dc2a786bd0fee115453e880f04b211dc2e883a1009a028c53e8b3b053214ac0b48545039229ec3568a750576296c0ee80788a8b137c094884888ab1ab43588a750416151448082ef106109de23b854f0d7a09dc53a40a3814622bc53e40a384b201343e3852b08ee153c3fb86bd0d5a1abc3588a7314ea0aec52d8a7d041618a44e383a102e215e40ee82b101462ad213bc3a109be0ac4137c04701d9013653986ad14ea09dc137825908ee153c35e856f009a096423b852b0fee0e842e884548adf0ac40768047120e06f2026c04d14e61ab453a8a7d04fa09dc23b852b14f60eac2eb880f11c60724568856f09d20bb44cb45d784b211dc026852b075609bc3568a7512be1ac43578a7d14f2082c5398a7511ce17441d0843b0bd115be53d8a7505622b7c55a414b8b620be431b404d94e61ac43578a7d04fa09bc3fb88590bae29ec0a5804d13550c5619e815c836b0c9c549407981e20ff41c98ab4809b050c53c82590fee1fe4137827704fa29f435686b11176230c40788e314ea175c5398ad1009a2574494812b109501360e48a7314ea153c37f8079039201340f5857d132901e652b848d05fe0e4c03c8544809b29d42a780a903622ad402680f103690b4e22e84e284b30b4c53e87f70fe61ab435786b114ea0af4539829914b609643fb86af14fa1ac415e86ad14ea0b4c5398a5b0fe61fe44688a7d05be0c545268a78862b14bc37b831484b3234453c88af05be293437c8a7b158e15bc094895f011e086c5528258836f06dc0928196862b150c3d5856e85a714ac3fb86af0d621ab413e827704de1fe45398a7d057a29d418a833114f6257c4ca8a7b14fa0b7c0b4866b036e1bdc169466b859629f416f81c914ea29ec1cc8ad114fa19ac552883105621cb242cca7d115e13ea18ac31514f11cb61738ab48cd716cc1628a7885a7150c169866a8c3721fc298803d016115fe3ba823088ab0cc453e83e30a42182c2d98b3f02e202d42b1435f88ee1b2a096c87306bd01c645d894910ea01c449a897d00e221d4396837f065e10f442c894913d2274429e865702590dfe4be89e9138904b6443889303de0dfc2bf411583c21492038c8750386037c06d86b106f604540968455087a01c21a5ca4b115a2ca42924281852e19a4145407194ea29cc42c8949117625f44f48071138a2744449831f06fe14f41a5849300722b4c17782eb05ca29ec3348a790e0624240de8281115a14542d98a8a85030a0430d445581b6037c1bd8a750d6229cc096811510ea21644a488bb0386276c17983270866180c4be89e900e22744449845506fe14f424980a70cd20a0453c861b8c360b044654a4587221bca4edc87512fa27a449a812d1389103653e89730819130e0de819909851b3632d86cc8bd329cc15885e903792656150814a832729dc09281b7032519fe02181b08ceb19d433f85088f87057c372474d84821f0a030c74d00c229da2f5c95515ca17aa33ec67d14f108e611c8ca303e607e463f8c7d159a329249eca7b14e610ec49e43db8a7a276a121c3db04850a3e1478a449097036c4ca47358e6a212a028c01100a12ae639a8ab895032a045394a6f94de29ca574ca7d0a5e2cec28b485590aa29e205ec08b01792b064628ac08d830b043604a8d951a06fa2f8c42d0be122b64568a7c8973007400c87ec87cb008c00f87ec815b16cc51783e514f62bfc25c40a9815202b426b4ae3807e155226dc2f909b5286e0948a1a95c325cc4d54a1b8a7611c22f2c5e514ed2656188899c91cf265453e427591ce09d23e1c7c314352b7e2d782e7076d130e17684c286f30de4651877519492b76427888911320d422bfc57f0695) (q (ReplayFast.packedGroup 6 0x2a6a430cd9b10c1254e50b8a6890c321844a9499f93c2274c4e4442d864e10b42ef43d79b362274430899e87a70f4c1eb80e48a070ad428f42138c16140c29e840482db29dc0d8816d04250f262d783c891fb066447e4a21915e288203ac12300e90d4e1778352896b12d46fb8dfe95e325544c64aed94ee14ac0c94a918a9e0d7a42fcaf3199615d2424cd9b10bd1b0e32d86c282bf057c4244a65945a29f2515ca7508a22992500ca2b14f526163898a008dcb05d437244619b3a118230fc2b50c3d0e5e1cb89848143028454846018c0229f2575c28b15960a1a572c1bd05122b12570c219125231fa562c4331589210e177832910852b5e0d8860f024211c256aca73054200f429d843492d732444b545d78bae28524cfce171c06254e5388953133e36ba569cde111aa378a568c05103610dde1bb8af0959b01241ba40d594e60a5c06a49bf8416182217dc5a705f509be53a80f304dd23f623b89968483170c53c421984820d544df88fd1195085610a82190aa92b1e1d18abc831f29dc29d818e958b00e41a74aa593261fb450a4a8d94d21f645014a2b885e1782411c3550e920792382ca7b07221c121e3c3c70102208a361c0550ebd137626e86c29417232c50a44d389a6190245ec949117a24aa501ccdf1429272e1758a18897b130457284bc849f29d4356824e83cb07941aa89bf11fa29fa4b5caf5193226fc4948c7f14fd258e2548a170a0231fa0dbc599036d078e57a81e292a7372c4e547c59b96280a04acdcb0129168e3e285a290c31f146da47818f02168a42fc7811b69092e680824a8fb3340450542398472335a3d5c23919b1002e11c800a83e707cc66b473583e63362256c1f30015018603084ac8b0301842c044a980c23352120c24109511656120859483cb079425446e38f361b8a1dfc31f077d1be6301861d0d750af615e8a7c8c3f11dc30f46cd86521b3227dc86f09f5090e39a82428d270cd434946dd915e1c0a368c95314f9121e09d8486890b12140bd86f88ceb1a9c33a46958a9e2182333ca2b14f9170651786dc87332b5c53942d3857e0b4a190c0fb0731014619080508b430e5c568445995c229f20accad314f9045e0ac811686df0dbc53a43d192d629f217ac32d02fa00ba174c3a910750a7e17a82e8822b182c08a424f8cce29d2104c59708de178a0f4cd93009906de2cd81b6837f17043ec41b78da2083a063c60b12e611ba026ca79009a31fc0fc81f3036e168434a804d018e29dc01e87a4818f01340db824f0b42342c3c58a77053231fc0fc81f3007a29f4439881913e21cac3ee853b04460a7c1208989130e06fc4198787025211bc66c8459018e21b464881e9039621041e882b104111a566658cd70aea09040df41b7809a31fc0fc81f315da09040df404d809a07cc1208594809b002c0268a7919962a9412785a11a16337c5668694809b335c2cd824f0b4215d40db804c8c3700cc0b9832912c506de1208595151a24a463e8433007a0a643f885f302b60a6401e84330a7615e42cb81b70eaa133a026cd0b14f229f457c8a7d052e013453e8297181e303435689510f5609042ca8a8d125231f4575816914f62b54483861b0bc6165a026c1e50b2a2a34562892918fa05d401e8531009a2ff456381e312a2217c3d583af14f62b5430d812915ed2be612087210f3e2a3463e87dd1096261c4c487431066031a57bc5e3032d2bd60f28594959b09044008595159a2b12245c3a50c29116666c8cd510810de64b9848a841330340f28bfd151a116466a837904112bce53c8cdf098a20c24c1c0f10116035a1acc8010f1613541ac880f0f3e293441989830a492bc6175849295db002c66c859a95d70ebc63e4adb8a7606da569c97d10051a5666c8ced0d292b363c580c717fa1ab4563ca75181e1bf40f146e384161b8a552ccdf14f2002c2ce859b098a332c66b4aa3917227420cdc19b0609045e09d8116953300e421a4a958a5605b428f421f8142087a549c193056102d605a84ba8ffb27042b347f78f161ff43fb4a8b94fa082c1674805900a287a497c08f125d273e4718a7c8def261c20246e383661b8c37b4587943e273c4cf858694db264c52ec4b90f1226da52bca7b08762b6a525c2e509750b5653c88250dea0b524a6ca750d4e1a2432f446594ea253423249f394e6020c54c477f94e6023c21d82970efd247653e8a95168626823f7c60311c11a4e30187ee878b247458d8692877f0bbc29484770eda0b5c1448616818b26244c389c113e503061df83c5018203123efc7df14f12436705890d1c1922ae53e88a91155276e1818930849b0f2c12649d98cd201ea2b5ca4f0ad526ae0af852b1375205e0d881c50106082c2898816829f29ec0a7856105e205c24cec15b05b5254e51f89d88dbf180c36f48d192fa2342489c0f1122524c64398a5c912721cc44949299922140431046d18aea28e22b2c6d10ac905e653c869519da337a0aac17902aa1d9210bc0df01b2085a22bca7509d213ac158845101da1fd422b49018a82152c54343a788ee0e9a3dbc9510f6d1076526879112fa0b3420e4675918a19d23a6c74d0b011e6666f844a890f07ac243875e817702ec27041e9981e29d453986fd03d116a620987988b47168c2d4899f1b65232e1208458915b0ac40a882f9073d229e011801d1546) (ReplayFast.packedGroup 6 0x118e7018e18883b16642ce439b895a166a005c00b0b350e66757859283ab3abc0ea435b9d5e0d6a0c3c92b030e24b21c9c0910a110dae0078a3086ab00345304353883a29f2190c54b08c50b4e0ad836a858b11dc39640ad945a02b2030c26d00c10a6e3ce867484fb037c190426d843212a20dac4770a9e06d2134c07d0361011e53a80f3008e03b2116c55d0d35078e0f1835482b30d9c2dc41178a760d4a060c66700a1019e53e8a4f11550146028847700cd02f64448b331119019e05e8a7b00ce0cc422c40bd817a29f40338a6514f21e2c5398873087625cc4ae8159045a1a8406089d511c902f60338a7d12da28b453c82c480cf014413e8117073629e453e8797093e1ab435786b104d2127c3568a7314ea29f43cb811700a20e6c13e82bb04de1ac4357826d11c6203c03381eb04161c6a033c54f14f60c1454884a30942019c05e426d841629ec43985270a9e1af453a82bb04de0b2c2ff862905a609dc45689f9011602643c6841306820ef41cb84a304d909a613488c30dc509a62a786bd14e629d415d826f14f60b2c10583990bfe18a413482930536263416988ad0726168423e439994e629d4439820b0bfe26344fc84130731127e08b880114fa1e5c26a8a7888c71724271427d822e29f41ac8a78822f0e6c53d805102ea29dc5398aed05321a7416581170f8e047c231411780a205d45398aed073629ec53b82990d3a0b2c13e81170bba118e21d832d056a0e5c0428340873729f43cb8051115e24744d085d1093e29cc3fe846314ea0aec13b89f9019e0e6c08886b11515127e028854f036b14a40da447d93f22ad4224864304d911b605e81bc88bb0b2c1c940bb837a0be405d445797fa2aaa1cec5d71325074e3ad81d2840b337c2c2405f80be1e24102433f889a0c744ad431387ce2434189405180a229f2191c72b067d0c4e3bb877c84f70c8c13d42df8bd606f2153c53b0986028a13dc03d0a760b944ef421790fe17720c6c60f0cb9046e307866e80af21cc4a24051831a046c0c68a79134e29d402b80550576116c53980e5013e026410b826f033229d402a855d00a20a7c3078afa84db11f43354217831a015c53c89a714e629ec51783010f2e29d402a845b0576039404c826f0332271c4d0860b15fd06963958a6a82b3273c28b405794f2015c0ac897d06fe085c39882de80af015c53c89a7031b29cc53b8299007a179a060ca77007a0a640ad8adb031a127c531405794e61a0402b8a7314f22c0406081a4837336746d78804834b28bc3908a750576115c137845113f21e5c43988af14a21a5c1d0839f037a0c0c35e89fb135e221c4c48987129e06e4368405794e629e43408a7314ea0aec1378797145e22bc34b82a702b609b413d8a77062629440d581a507421af433781bd05621ed4235805700f90a9e43988af128a1e5c517869714a20e841538721133e0e744c48987106608d408887f71272253c23c439d8e421e5c51788af0d2e29441d08a7314ea0aec13789af0d7a24240de436b853200f456d42a794e629dc42d8299007a14ec09281950826287207cc0f908d9088e53d842f07221a84572419b94e600f421981250869063e53d8a77007a151a060c6590181058617c84e909b1046e390837e8183030443988c51186213432b820a81830304395837e8183058453a879714e6046c0cd82bb06f2030453a865b14e629e415d879701da28bc34b8a5107420ac435e82d10b1e1b4449f89870371030653d8391085e063c53d82ef14ea21cc32d872101da0ac407a826f0eba29ec11189c90d7a14f42a4855b15b203020dcc72110e620cc2af899f0fee275c1ce419b94e6058432d86810625063e53d82ed0dfe13d4453416182c229ec54f8a7682c329cc0b08a7508a2196c4d28797145e1a5c52883a1123105863cb8a2f0d2e29441d08a7314ee29d432d88730336033c557892b07361ac4105818f02c226bc35e82b106d5066e539865b134a29cc3cb8a2f0d2e29441d08918831f29cc53b803d0a7629d4224845d0826198454981b9054e03b4321818f0342066a0c9ccf70fbe33d20a5c02300420fd2080c1010206198a086c10d021e198a00cc01900360fd208dca79023625f4401411b94e61d642be814b14ea196c53c82bb04de115c39084510f2e193c04f89a5023629d415d826f0e42196c3cb89a5145e294434b83a1037a1af4439875d133e157c47a89d71312261c41986d1127e1fdc1ce411b94f60e4421786f310e616d40de875d1392088c29e811b060d052e53b815b14e6196c3ac8a7914ea11444d28797029629cc3ac8a750cb611444d28797145e294434b819314c5052e53d8391085e052c48c411b82361d522daca7b0722052e1fc814b0b69064e53b853b03252c063c38a72923329dc2f18a770a7611523acc7d30eb21c841bf865b14e61d64340831390e61e5c3908a2f138e26841688a510d2e261c1d0883315f624ac496855f030e29e43fb83128eb31e1c53947579b2621822beca7d0eb21d5c32b857d05be1162333ca7d0f2e050a116ca7d0f2e25cc333420592321fb20fec20503fa08b257dca750d7a0ac457d4aff8ba20e7a57ec6790f612bbe3f88288934700f421d82ef0bba2bbc4d14afb94ea0aec0764af98b0e37aa411cc9910452bde18e837d15892a3e50f87c494d31c84547469b8d36))))) (q (q (q (ReplayFast.packedGroup 6 0xda4099458594fa1614292458994fa25cc2924585967e1482110c14b044101ee53e820b00f510b62ca82190e6a09b44208a3910c229c42168ab88b0709b467445819cda0ccc2e2825a8afb29e434387d710a915de1b486b680bf1d8402f425f999631f466f858114f229dc536825e8adb17442b6457194ee0a540948035080e0ee4115807f036115ae2bc87b50eaa19fa12bcdeb00c22662110c01904ae088223ac12103b611d22a1c6f50a85157e2b58a7880db29d404c806d0dd90b5616a8a788ab714a447e424991b22242030cccb18fa08646698a7700c209244c5876119962a344c5805f8cfa017a2a4cdff0032283a2a3c295133914d62f58abc80cb01940de448387e2264a1b8c04906e10b8624182e505c1148e511852285ab1e8416a452f85821b0a1f8cc9107e1149e0ee86690c1e292a284c5af0bf911561b4845514f513d6665869f0812115455244e39996055c6698c9114ee31fc465818e877329dc29d83b888ab064c46d8782885b052c086877a8827369c51c86730eae29c44c58193062d092e501824a84cb09942c543f194ee31f42808a0a837306e46f543d1880e06c21dec9f10e2e0f121dcc1db03ba101c3a981b0876327dc37d830a8643113c19042af92e60aba1b2c73f1391096e72f833304b50d4e1c8860308590c3e524857085a7398c1b242cd866e08c2163c9f112e621cc4ea830e855f275438b89cc84cb364c11d423d936229d2104c9010a3d07be43388650d3e16242c541ab8df627dc32c88250615063e66f8ce914f2262c13f8a8c82af1654570411b94fa230c2bb411794fa22ec4b8404394fa293c0214069823606c2021c8a90a4100a653c818f005229f436e8043007a29f4526897d0f2229ec21d852f120616cc41682c7077214ec169811700d211541d881ee8053063c53e8a790f2200a4021829902ae21cc0d58265059e22bc4d08a750c16174415d826f047a066432e8208847b27e40788413007a154a104c15b0576057414041ab94f6063c2ee804282af29e40d582cd047a182c021853b02b604a40ab8208847b29f43c882ce8357010c53d85dd031f29f453c879100860a640ad81ab12fa2934157852f120616cc29d818f14fa25f452683d1118623144f4887f008600a447a81ef08d2146c3a28665047a29d2149c11f0ea906ae53c829314fa28bc43f879100860a6401e82d306a610940d5435384ca0b3c4578a750c161a5c15d83a104de06f44fc84130fe10bb61c0831885270a4c30581ab0a362812149c78714f6010c0d5851b10fe29f453c879114360a4c53e41ab94fa29e43c880290086199453a81ab0d02099653e82cf115e09920d5c02903550b3653e88af0d490a4e4b98292855f28bc3c88a4d14410aae1768746808729dc021860b08ee21cc4f888f48527160c3918a7d145a160c38e8aa6851711a4202404380861a0453e86dd14f101661be8616808729f40218681115e0b445178a790b86261c4c08a750f221a5c1d088df00b224240148a75057609bc0de82970bd6081c16d425b9cc239fc12d81d5088e0d6c0eb4265930e26244c042479d0e091a108c60311e907be1a982cd13d203643918aa280f729f4527807a8087055c53e81ef14f21a04457897d0f2228bc34b83a112e6016402141a194ea11444fc4157880e0a5c2bc80890f0a01f633481b1045601f2021c40700520a5c2bc826502ae0a5c2198039158a010c02281b10106035a0abc1bd03321af42f58127026a0844103815703420a2a132c579052e10cc3aa80830aaa1ebc1a2834307e107be53e8681145e22bc2e18a78835708fc3a7407b80f629f2004ca470011069e53a8c0f0dfa0182072c293055501ee45d83d080b329f43408a7709c629e402c88af05a225f44c38ac9130229d41378297120e069c0d786ca80b329f44be8987080e1ed40e2820b14fa22bc1688ac9145e1e4434b83a1080e1ed40f7837b038a22e40b7817304561b440bb8175133e01ec53e88af05a2101c3da81c511722b240bb826500b2014c072837b035501ee4a88655126a24dc49c83bd0c4e01ea0f7ca75013e03920d5c655055e07ba072ca751456114435e81ab01c9138e3408a7d115e28bc2e18a78828725cc0a188bf0b050d2e53e88bb12fa0d2a26ac37b11b9134e1ad81d68987209432f423d859a21ac1bd823c88a71a241c9436f8e5221a4408423d8caa08f2113c227038105fe0bf836e884f130c10c43db9d0e114a1dec81510562a22197c6ab0ba90af62e884d6846f134c32440c1920a082a03cc6a71179019e2198755084d014649c880b0a6900a6014805100ce29e2038c53b158d00a653d8029075e29da023c23707b500a653e882f14fa01440608047117629ec3cb87db05de10ec567807108ee14a415e832f0052022c1de404780f211dc294804680f329f402888bb14f201e4305875080f329f4390887300a229e445d8a7b00f229d415d843b008e14f446386f70abe262426a8858808f030453d82ef00a229f445d8a7900f210ec0238ad90779011e53a82bb008d0af645d86af057911fe294847e89ab1af4137870489871d2431044ad80720df41a344a98a7a157a080cdff0202283a0f1c1e50e92078a123c5cb048d128e6c98780848f0e6473f824708a60d6a138ce1304e10d961b28e72894320dc2e3449f9c0a386223ece030b79) (ReplayFast.packedGroup 6 0x11c0428a75015a28bc45780d300a2033423b8973138621cc4a281690a7600f414c89f114f21e4436889a114920cdc3dd865b0cae167c10586790b2e242408b851b064a23ba08bc113087a25bc17884930096156a089cabb042a01c2069c5c314f1033653e81690532034c28d849f08ce26d2042ca7b015a00f40238a750532033408f8169078e0214069c43b007a1faa066ca7d058e29ec21d803d0fd6137453d40ad9b4e00a46488047181e185c4b58a750dfa00246fb8a7d1a1607a470f8a7718fa14041638a7f0bfa397c51c84a3015a29f434088af019a1c0c53c40cd808e033453e804714ee0b1c1068a74819b2ff40148a7d14ee0b1c72f8e1f1bc207a46858c91181e31f453f896b0c2e14042fe8a39094600246fb8a750dfa2ae43ab836708be39b46d38d930d6a29e41de8549113a263c2c080a303dd02b62cd8d930ce61a045fe8ab90d6a02b46f0875707b6117c03c889d0183189c0818548815b1bf45fe8ab90b6e117c03c889d0b26198453c889519bd028e66f88948117227403cce6d06660e62023ca7d10e61edc3408a2f115e0b441ad89870b8629e2004c00914f6010c53c4009887629f445d8a790f221bac1fe81170b66182c0608a7500120a6401e853b0146154a004c02914fa22ec53c87910dd6045c0608a750dfa303c0218de307fa397c2628cdf06960ccc00484cb1cda342c0f48c9114ee31f428081f90c421eac5798a3900f229f430585b305de10ec294847f077e26e402380ad0eda13a453a812b0562022a03cc47d1316168c6c98e1f109201e42308bfd1129030653c87910182209431887ad0abd01e653885b8808f261c4c489c109a900261d78047005229f40048a7510e627c421d8a770e2e0b1c4258a830a7a0a5c2d788c115762bc2023c94914fa22ec439892b005227c421d8a790f2214b43758a4f07fa045c2be84770b6628a43708987131226e409e82ef0a5208dc3b688550d1a06cc4588a670226213c1ea829901990026179887313e22414004893100f219643db885710a6082c0c48a070f3604b408d8ae90352067c240893d0d16011a045c08b0b22034c1528308841b11dc29482e30f9e14c4218820d024e0bd4236411b917608cc08d860112f60dea2b0c5a10b9508de11b86408a63021c56b44dd8a620bbc1d3843b053200f44c1832d064a0214009895f12cd0216196843b13060ad404280d701e60e5c4b4449f88ee218c1778531010a0eec4ba82b486fb13742b0424d9012202c23c4079849a21cc03c41078cb227c441281070c22190434181490da504f64f8863b163604f20fdc717108e0a5c485406f8602116c24f8a130fce012601c837d009203cc03781fb0afd0f9e1de871707ce0eb447d86c48a9337dc6f08a7b0266118c2a48a12870b29d460786fd070914fe53b86e90a7d13b62768a748c4f378443086b50203378453d813308c604041d645ff913a04cc231869f081237fc3f68895094116e631a8a0f0aee16e2051c0f301e2028a2f4c89d1bfe263c43385808b07303c4b58c911556160c3878a088b3311dc22d83010a9a24442cc897e8b971e9c14145c794ea254444f45c194ee0a6410085bf14b1119653c8a7508ca0b541bd42738ee217a432582728213043c0848103104a189a24ac54d092914be41286c489db269429787f4896b25043f384a48673204c19c449f89da15644a044838906128212ec25d094111f64b58c9114ee31f42808a7f1411111e35b84b5093d0ff653e88bb0b8d0e7621d8a7d01160ff42e088b30a410d6e1bd86be85930a540b48282821b369c1ae85fe8033052c08680190739075e41382c883ab11f42e581d506b6075a0f7cde1037237fc0f7435b86b6111c1998e7c8ccf262c52e865e822321cc4a78110801708e400546658f56002a30bc6170f550996433886508aa099232fc95314061f621e8c57907a100660a580190e7116de6fb83690bfe132c2db41ef9bc207ba27ac89d0266118c27a865e8bff369c2ff8d930d6919866d38a110ca9078e2ca81e30e6a17f43a4826c8b73117c44e83988b3725f450244d38b3629f2250c46115f10f6e2dc894301290e664c784a1073107be330810903dd06e66d381b887330e641ed84d28cc3378453d8867129607be6d381ee8cbf118457c8dfe849b1c9c12681ec8cab364c2c3464f9b262be231ac3690b7118a62b581bc8c4f19040e086ef0fa112ce4a9824a84ff2a1413f824a831f332c0c78060833712cc0cd407f8752077403f436b802e058c1b544278b2a109c0ab461792d62bd441141d59d020752223ce81088d0f6e73f83da88fb398c73743999d0e0e6204ac09508f90d9e1b3847c8b6f29542db45ff812a16da2dcc0950b7109b613688408bfb285c42045878b0e1f122f8ca1f1bd9179e5718a72831f179c0c74523903218d2261c52314f90d562618a74801f003c1aa400992b20022028c9d700a1179e0f189628baf28e40db84a28a5b27bc296448d8a6212343e145d593e219644ab884f15ba21fc36a45c98f4e0b12021ca7d145e1e440214329865217c2145c9d50515171e53e8a4f0f2216122dec301144a0a2456681bc8b6b1dd43dd459d9bd62ae44cc44dd8ede1dcc26e459b916e20f20f1c1e302ad04ee00f801b026a2a4209bc48f0276076c09b459981322a6a252c313094a204c3b345939bee)) (q (ReplayFast.packedGroup 6 0x2a5c4c58861026609840a187791bfe12845fe889481f329dc069800708660c7435d83a9074a172438b884a81a729dc0698a7901f227c438b887314fa25f44e240f9805206ac53a800714fa25f43c88353059e29ea069c125005227c46488a7718fa07e449487ab0e2e29f453c84c5078a034c6c981e901f229f453b80d3000e1c5c4f8812510e60ffc4e4853d080e210c298800713e21c5c43989c90a7a210c53a81850c6d03e653d8de110f20eb46fb80f9181e05e408d8a850b4a2a5c53e8a7b10f200a438b89f107c2397c6fb83c5075a37846c98791098a369c4578873138a0b445418987033e342c4c586b50c4e09840a187791bfe283c18b85eb040e238207cc02913e223ac412814881a7001c1938a7d14f2001c0698a7508a2291453d8791115e29dc16380290e2e27c41e283ad192231f40fc89290f5604945798665098a303c08d8a8504c6128c6f088791bee2a5c72f8cdf1b4e0b3c1688987033e03e43ab813304c200a42628a7714fa001c2288a4514f622bc1688791059e261c0cf80f91a16397c43c8df71bc21bf4736850118fa32446c984070d6a051c3318a0f1bfe1de44c7858104e2162c4f28bfd1129051e2948477000e073410087ef0c6e11bc103825905bd034e53e8a790f2229dc014882501a629ec51787fd115e14843688a4914f61c5c32c8613135a27c4345889312c2014415c867b06f9034e01487170cb220943098a7d13e2001c217839112a221cc2ef8611028e034c48f880b1452275c0ec41439cda397c1998194824b00a46488a7718fa07e449487ab0a0206246078a7f0bfa29d438b89f1024a29f453c814307c2397c6fb8791078a13140f48d931b4e21cc50287bd130e262466f847d0b4a2a140cf8d0b1316069453d8de10c4e0eb454b826100f21de46ff825d17fa0e120d2c007080e210c298419f903220cc3024189805229dc4f8812514fa29e4475882502931c5c4d6865913e221cc50289611392261c0a4414394fa1e44014871713e20f140038433028621e45278a7b05de21cc3de857d1176070454185b10c9206242444195931e091a0a4c73d0291050e0a18a7c831300e41c78346830b06fc304414985361c02092c02913e229dc38b8a7d14f20f143c88a790a2214640038029022e29d44498931104a070418187f9030a07ac15e40a39a161bf40514109949e1e443478108821729d432c85c7123e042a08dccdf08f9045e219832700e503e6685898b19be11f2069ca750cb2209453e87910fae171c3418149028a249c2778565061e1b3c23c40bf88220f5a056c3350df101ce301861d0bbd01be05f8a86800f01bc53e80070e560dfc53c806f14fa001c1ac8a77007a1e92037ca7d015a28bc0038797115e1a5c039830100de034c14c8a79103203e421e88af05a2163c4c38833046903e629d88af14a200f43cb8abb0fe2154c0cc84e105a2163c4c388330692188c17581170561034e0038a7509e202b60378073134629ea039c029000e1cac037803d053229f44f88873049e01cc3ee8a331506261c4c4883310da1fc4089407394fa02b445780070f2e11dc0378a2f10e600a439589f1049e0a6422c8517018a10f403940ad94f60ebc03740858fe2133a039c03d0fe2044a037ca7d14ee001c53c8801034a1ac4357879715161a02023c9b31312261c38b88250f1e011c38086530e7a1d8a02cc6c9044d011e3c786e280131edc4a88a05065e082a003ca7d010a01bc00389a314f622bc3818a78800f29f40238a7500de0a640148d0b0012303c02c868100e602b46f089731cbe324430b8df703d2387c6c98a7919be2bcc2628a390f02034c53a86810f22268452488af145e014438b86d110e625144cf884b066e1934126847911f61d043d880f9000d034e63f8bfd01a5045e09284eb147a062a069ca750dfa303c6488583131621841b3845f0bfe01e2056c9730c16045a039ca0500b301bc29d803d05320214023800914fa00a40b4805912fa268c53d8a2f115e034a02cc31f14ea116c02c84770602153453c8a7b0f2228bc457869700e6244424a84e9032a0acc2de88f080df29f453b80ad0d0201bc4be89eb0ace23d2037ca770d0229f40568d0b0052011c6078c7d010a29d40048df7140a182c4b98e5f0236378453c88af145e1e4434b8c9114fe25ac30b85010bfa28e438b86fd03d2387c1de806f1b262ff43c08ab9027b2a5c430808b88be04cc045411b94ee28143058301115e28bc22d843b05de29e43c886d113421a5c4bf80a5013229e45248051115e1c5c4398945133e212c47d864d0a7a0c342568638815b29dc023808514fa00a43408a2f115e01cc3818a7880e71c5c53a845b08ee0c0453c87910d2e12643858495122207ac27484ed009206f202cc31f0a520bbc02c859908ee153453c85d10f2210341ce819906be0c1c14f8073037902160148047181e29d437e800914fa342c0f48e1f10e602b414c811b015a00f404287a482370f84502860b0d0222bc4a28bfd022e364c6f083e11cbe166c6d38c910c2e37dc08d88af145e281443989f10e2e27243a087430e7e29e43c886d111f626843b182310cae1ecc57e820a823731fc1368a39094619cc216836708be01e444e813308c6382c706869f081237fc48a87ed12f2167208bc86312be0eec15340cd9072096a042ca7d0052) (q (ReplayFast.packedGroup 6 0x3742a94119949a29cc53a860300f60ea4305832713e210cc2458297075611445068b2d0922053c185865b0ca2167c4d2822b0cd218dc08c89850382013c255414f94e610cc14b85d103d61efc1c98785016e034433481190562054426d414992a2196443a8715126a184c34582b8828f0cf419d86690bb208ac041883a828b0224235414399962bd40f9896b0aea324453b8c7d0a0229fc2594125872210bc0478603052e021c22886150bb2123c0bd81db02321a8c4bb40bd8d6a2a3c04a845f017a01e208dc75706ce117c27a80788227086431e80071995042e04480f101a104262d782ef0bd613f2083c5af155103063af81eb0e1a030207cc2c110322baa070c29701061552036ca75011201b407885a88183223454e875e812f025c10f406f8186032403740bd913a164c35a8df70181024e49d843305e5003e49d84330469001e003800f14fa00a4301859a80a329d43fa8099055a103a021c37b06a90106130877900f100a6021868114fa29e40708007001e29f401489f1053200f430188250cb223ac0288093116e22d41e581ed00822a0c4d6811f0075024e014800f000e180c4f888eb00a214ec53e8791053210cc01e8093145e170c290860b130e02f432c882513e21c5c18589ad0f661cec39b87b0817b02f439781ed0fd20714149843481c322bc53a8a7d145e170c35280070c160a64219803d1226044a069c9c900821cfc58d8764817b047c412803d053226b401dc53b025215c423781cb0075014653e87910d4a25cc13e88b703da134c2394043800e003c53e802914ee29e4340804300a21e444d085d1147e292457b8301063a1c5c51784330c06108c45782cf15621bc4305819913e213844cd83390e2e0ef4439884b06c209444cf853d06a20ae417882ef06d901464398a7714f201446858007001e29f43c889f10422261c4c4819e80a3364c3408a77008602f453c84c50052303c66f847d1316324463e81f90a0218843d58a7f0bfa2a14003800f14fa07a42d2879114ea1bf430189f1055e397c6fb871700a221cc4d0899f1492014c08680d314ee1c5c003800f0c06212c29e8a7d017a29d44f882af0349034e6f087570266098403c87791bfe06e45fe8894817b00a400780070c0629f453b89f114f220944758148808f0d0c4cb40438d02010c53c40418e2e0d943b1400f94fa003c0238299000e10cc01e831d14f21e4405e88e301a629ec51785210082174418083a507520b3c428860b0a762bdc51b87f1086a066c0cc8a35032d034e003833f001d02f618e86ba813f24c418180e080f710cc19385de801f003c3958a7913e2011c14c8007086600f4439807b14f6027c46f810b15061fc4089409f80f6003c39580d280f7001c023800f10e627c4395853b007a10cc14c807b146617343f8829d04f603e419480f312cd014e2528b1b094a0c4c37787630ca20eb2007c047000e09ec29d800f0e2e1cbc2e0400f808e042414c800700a6059c007828501ba2a02029ca79000e10cc023803d00a6041c084827b14fa00a44f8810b013e011c14c85230756059c334409f90e62a0c29d829901261e4452c8a7b14fa26842e888af08a228bc4f8816310a208ac0e2809f15160fbc3128657100e02f448d8183029e24541fb410b808e0a640038433007a29ec46f84770fe2044a084c0470532041c06987170e5e1cca069ca7d14f200a453a8825000e29ec5178a7514f622bc4a880d2820f29f4023807b140a0f843058a1a81f3011c01e887314f200a44f8829914ea19644a886d51116060407c87170e5e1cca07cca750cb220944f88611028a041c2e6407b808e00f40038433064e1faa029ca7d008e00f4003843314f21e444f8829910f2293c53d827b0a76085c17783470c6603e44c1857d0f26014c4f888b114f2011c14c83ab10a2071403d40538212059438b872f0c5e070452f87e9000a014c1e6410994f229f452780290f2215f443c8a7b008e27c410b86330d2227f40e040f994ea15bc08485d50db21732069c65913e221cc0858960808f29f401480d314f21bbc0e78a770e2e001c3c8811b063a03e429e837715ca113411182cf1366011c276411b94f21e440038a7701a600a42ac871713e214bc362815514ea196c08d8a4d03ce0f7c360411b8236397c6d38d9301a6064c53c802914ee26146858cdf0e2e14bc607847d13161ad46488c7d03f224a43d58af3147219cc02685a50ab227c40aa865b0d8a0b0453a80070866040c280814301a629e40148a770e2e14bc2ac89f102aa196c36287910dde1f540e78007024a034c53c802914ee1c5c297855913e2055432d86c514ea1e4400387d5149e215422886c0828729ec6f088790eae2ff46fb8549052e0f6c1c28451080e26441308285157609743d3814314261ae2092c2c114ea114407683910d8203cc2b689768237034c53c802914ee26144f8800708661c5c4ea81fb03fa14fa07cc007063a10cc53b81cf0e2e14fc114803f054a2bbc1a740d381a603e453c8a7d000e0cfc36e8a7a81f329e426280d3060200a46488a7718fa07e449487ab0e2e14040038d9308660c7419f804d14fa1aec53d8de1115e01443c883a5075221e446f8a2f0b860b4434b85211bee397c3058987149217240cf8d0b19be2bcc51c878101f2274c023867714ea303c25a86fd08fa) (ReplayFast.packedGroup 6 0x1064105810b1576144c29a4051808a29cc01b802514ee0a5c2e885f508ee14a44b28909058a2aec28f819912621c5c4ff869480931a04539404588ee29cc14b8045009229345398045052e180c527802514ee00dc2e88b2d024a29ec08b828d03ba0d5c39085f5115e0a8c0368873149228fc1b986ad045e10dc49b848b0ffe06d44f08a69095e05240a7820a8093180c19e833b0a3a290a022c5d1149e293401b802514ee0b0415d89f10e2e226c0f5870d008a187404f404594e60b0415d871713e2226c0f5870d01c611d404f859f045500de53a803708ee011453982a3006d011603685d1149e29345398a75006e180c439802514ee0a5c0228049077a27c438b80690a9a150427f850f0a220eac362807514ea11440e680990fea269402881c1055a196c18184d10eb6223423a83ed113208ac219876a80eb01d453982970866013a03ac02514ee0b1c0de8199121d01a60128a770ba229345278037008a012438b89f1077a29cc53a887308a201d453980370c0629d4034807a80eb01d40e687f5134a0b04156865b0d8a1eec18580c103821dd40f58899060a0c6c21581d30cd901d62e88a4d037a0be427484e080db0afc190406994ea293453980f3004a29dc2e880370e2e27c422886030c3a0e9412c822b0c6e19a414789dd090e196c07583dd079e1384321842b01fd012653a845114e60a5c2a782bb034205e4479826f01da076c52080ba808b293409d802514ee0b1c539812709d601142e88b2d149e29cc53a8037024a29ec457802514ee1c5c4f88a49147e24dc49c8337097a045c3dd85130cae046410540458ba2293c53a8037024a29ec457801f0036180c14b852908660c9c2ad84bd022e147c17885b30b4e1d2c56180d0806f009453b82c7149a29cc53a82970ba211dc01b813b07420aec158814504ed00de01b8a750a520b8c3bf8530806f37840128a770e2e14041de8a4d14e6001c607814319221744527803708ee387c53a8c7d1bee2ff4484806d008a01240128a770e2e22bc02b8a49147e031440c89390599012668580a319be01a42a68abf08b6012454d406d949a29cc0038025181e050c6658c7d03f207cc0f285750736098c6488a770a0229d437e85d1149e00dc5fe82430b46378438b89f1115e015c23b8e5f10e6387c6fb8e6d149228fc4e889d713a6191c1f38d9309620ce454b886103d6117c099870d19be2274225898f03de1602034ca73000e332c0fc81f3181e07942ba839b04c629d437e82430b4637841998e5f1bee39b46d3875706ce117c2e28a11037237fc0348549019901a66658df704c901165398007199607e40f98c0f03ca15d41cd826314ea1bf412185a308ee397c73685d103d61bbc3d9870d075a337c67b810d0eae112c22f8133037217a201bc68114e500964f88045013a0094034800115be29ec4578037130202144754037808a2934539809d00d22b7c53d88af025214ac23b8a4f004a21cc0b48297165a174453a803714e604a414b87c701ee02ac0364037875600dc53a82ff0a5611dc0b4808901e202642d480e907d20fac15680a70156100c2058539041100de17288fd02e201d401b86b30a1e02a40cb81eb03a208c203ac52b15be29ec45788fd076e18ac3e08513040601d2042c325091901d6062828280d301145268a7308ee021401280750ba201a41d080d714ea296c15d82b103ba2ad2034c0450a5611dc042802502d229cc034850f020e29cc03a8025010a0274034850f01a9041e53a803d0a0625942f940d782d21a0430f84f115410356094852b08ee05a401e850308de0ac406a4069808a0274295847714e621cc042807502d201a44b28ad480d329d406b81dd01062acc4718a7502520a5c01e87330b2e11bc38b877500d20ac43dd80830b52279a06bc1290a5605a414b81b102da00c40348196808b293404280250ba2035c539812902d20a5c19e833b0a1e051c1158637008a29d440d80f70e5627c42958a73113626b40f5835f006e07440cb40d780ea035a07bc52b08ee29cc0af83a109bd035e2958a73052e00f42198434813b237c1d78a7a810b29cc24781db026e0dac08e81eb13e200f40b482970a561e940cb87170eea03e43b34069836220fc0ae865b13e21c5c2da40458cd209a2012ca4d14e6011453d85d100ea142c28a803d004a027414b8834808b174452680750a36142c282851514e600f4012809d10e605a414b8597008a10f404240458662180c2b9890914e9009630188730a2a1414285851b02d2293453982970ba20094539803d0a0a146c047843b008a0d32012ca7b06621ccc094859702be00ac012804b03a2167c2e989f10e2e15cc49980ed019e0b04133876703d611d40344045852e011406b409d837a0be40cc84e080eb05a45268a73052e006c00f852b013a142c1af803d00e902760c28a4d020e04ec38b89f10a560e9c539801f00362aa42d685a708ee05a414b85d1007a165c17283ab00ea1dd40e3809d08ea1eec4d689010a1e196c53a80f7107e11241334107820e29ec46f4107803e006c08382c7030b29cc14b8169078d060e55a826f08b905e64568a72820b303453a8ccb0cbe262c3e48193020905960ed89a882ab242453a405f99962a1402f824a82a31f9c185411994e6180c53a83270866122c14b81190d5e18dc1ab859f0066)))) (q (q (ReplayFast.packedGroup 6 0x37840238d0b1c3e001c6658c7d03f207cc5278df700c626244c3898117fa1f8c10c81a7007615d40db805f0b46337c6c9804480c700945024047807221cc526802714ee00ac0128a49147e2cb4390899f008e0de43908a73052e023c2d7806314e616bc439860b141a26244c387d3106629d449582bb019e09bc3fa81bd15e212a435e4063880a14f434082ef087613c453a86a30efe2304043860f05ad011e53d88af128a1ffc02386af0d6226fa023c2350ff6203415c403980721a04539403b8cce18f466f4039805629cc01d8a4d14e610cc0138a770056009414b8a49147e2cb42e88579080e00e400f8127026a13ac0f88063007213ac5398007024e00ac2bc8b2d004a009c53b805308660a5c3aa823f010608742d988af0b8615543058345008d018e43988af12a2018c4398007052e07140ee8083043a179c2898989130e11a4024406387a21ed405b81c30c361544048865b0e4a082c47a851713f6278451384d90606223c3b587930c5a1a0c364881509dd00ee53a803b0c360f42029c9730bb609f445b828a807321cc0138a7700a6009447a89e1010a00ac5268a4f0ba229cc003807100fe01d401c81bd07420be40ee80630752155c052803b052e292451f8b2d115e144c10e849b01660fcc20f807a810b29cc03881dd00c600ac013803b0752155c052805314ee00945248a3f165a21fc47a89e1115e109403dc74f0e42206c356837302fe08ba03aca7300c610cc14b855480e3018c2038a73005615e414b80b680c7014c526840714e600ac2bc8433004e29dc2e8808f0112020c6f083f50eaa0f44568856b038600cc30d8829037a30341d082eb00c61c743ca8bfd149a29cc0038ccb004e31f40fc81f303ca15d46d38a77004a293c6fb8a49147e1a942e18e5f144e364c4ef804d118e16ac6858a97147219cc538813304c221cc03c88f50ef227846ff86db04ad018e10980b080a729342038a73005615e421982970ba2182c1d080530112020c31440538d4602dc03f81bc808b397c665863d0cce046a013c02712e6014c01289d50e2e1012013c071005629cc5968045149a29cc038802b004e1c1c01885d100ea29cc0ad829715b6165c21981a3033a058447c81bc808b177453d88af00d9009e2e88a4d149e00ac038807514e6001c0948579052e2cb403d801505fe11ec2f7865d008a29ec27581990112021411584a700c6086c22782530856009a042c8af00d901ee539800700562cb4334899514f601ec5268a73000e19a4015857903622ab42e8807102b601f429d8085093a28da042ca730742178c2cb407b915e01b203aca7302b606ec2cb40718a1229ec4578a73005615e4596803d00da105c070875480db14ec539815b0b2e04a403685131312261c063898102aa178a036c53b14e6001c0ad859702520a5c3e685e30f9621a2034c1dd031a19a2029c05300550166158818280a71e1c53940458c1e0e82020ce5f0ce637dc05e402b804a01040158a048077077404183a9156500ae53981290a7600f40348407086627c414b8b2d0c1628344b980c700761c5c4f98a6f150223e442885970eea00ac3dd8071037a195c36682030bca016201dc973141a182c53981290a7600f4034840713e20a5c59687330772047c2df872f10a2016411580830cae2acc3dd8a75104a00ea020cd93004a2814439860b14ee1c5c5398069086627c40128297149228fc2e889c913ae010460689090e2e27c46078c0d0cb22094027830b006e06644a380450fcd01065268a73000e293c3408a4914ee1c5c012899f13e227244eb805312e6397c4c38989141a182c0268ccb192208e463e81f90a0218842ba8bfd1196254c02f8781077a01a421982971bee28fc020865912a20dec34589ec808329d437e804f048604244db8cdf1bc2112c4308a97094204cc6ff804080d327c46488025149a29cc0038ccb149e37dc5248e1f10e628141f08a0d1cbe00243408a75181e015c37e8bfd1b2601340348a4d14e600945278a0507c221cc50680070d02002453a89091b2601346488bfd1556332c11c81570aea1bf402b8c0f1cbe387c4f88df714920ebc29d81291bc2031c3f6895304fe1e040368c7f0e2e27244cf89d707ce12c454b845f19be01e43a680be80db37846c98a7314ea1bf46078007199637dc121886106ce117c03c889d0266111c22a84a10f3101a653b8c7d0286140438b82430f0227244cf884913ae0f9c2588cdf0896118432a8095011501660038669102d01460038a7b140226541738668808b0c0c18086d4806f0cdc4d64025949a11dc0348603006e17440288045004a1c5c53b4045858a29340348603006e174423b80510bea06d401b8951008a009453b8a49147e26b429787f90cb2224c3b986f50f7e010c277898700b2275c096406980d200941638a7680d300dc43987b712a2009453b8a73000e0a5c59684770a521a044b288af00d20cbc10585130bd610d401c8033157a245c2938669025600041ad84690a8501460ba816b0a2227c4412889b03d61c344ed84d6809306cc1bd89f4808b00dc539804500d201144398037004a29dc5248a3f00a205d40b589f10cb22094345861300920ae4457857280d3147428d82970d020cb419284f111d9014602880490a2a141401b804510e61edc4a88a73052e2cb419888df065e) (ReplayFast.packedGroup 6 0x1ffc034899e806329cc34080cb10e6039c0538a7900120b7401c8297008a1484483860b0b6617ac0188abd0a7a0c8a088c11105ba29e2088ca730d02032c14b88730e56039c0888a73052e1a0406585db10e61f4c53a80e7007a14ec09484970112029c53c804500fe182c2d989550f51044653b8111103229e2088c7d314ea04440c387fb14f2176c368804500fe1ffc30585b30062267a09bc0830aa904ce53b81690e6504be14b8560825b00544ec40c1800e030205fc0bf14e502f605e8a7282570dbc5394105884e0412043c9d5010d049643886a8804f001c013404990de012208ec0090851011e0238a72814f029c53941078012041a08cc00702c9045e0ed8484821f0024473410d800e332c2ca81f2800733d43b0800303ea00743d4410b99221f240c741098f4e1fba003c00714e5031e0638a7c80ff01fc53e407580ea29f2083c24914f900260048a7c80db01b453e40ff85aa29f207bc8d114f903ce1bf8a7c81e315a453e40ed959e29f2075cac114f903a621f8a7c81cf21b453e40e585e629f2071c8d914f903863388a7c81af0c4453e40d5930e29f2068ca2314f9033e3d08a7c819b1e8c53e40cb915e29f2062c98914f903060e286890726009a05fc43306dd02f607880f3157902ee53a82b108b6039a05bc2f1096e211205aca73052e02c2059c607016329cc39787170e6502ae53c86ef02a501f653a8659104a253418586f510dd00c6483803080e3007c00d82e50ab501a653c8a7d001205d403889cf0842108c03e806880e305d4193860314fa295c29488af137601c203ec529137501460288a7900fa1e7c53e407d80a229e453e80b314ea1aac0a08927016a16cc53c805114fa1e840598a7506f6001c14b81e10fde00043d38083011a05f40bd847700fa02c429480aa816b082c2e140ab81562af2059c05103c2045c3f740b194f201440f087ef0282249c0588a7900a207843f7817b02fa0a5c00382a9125e12dc46f8a00816329ec52986ab022e29d2055c2970f5d01460288a7d001229e2053c0f3104102062c6827480d729dc2808c7d03f224a464888cb0cbd016e4418a7c80a329f449385251312261c1bd8a750b0a182c29085b3052e10cc0858031957617ac040402f80a229cc53e802f139e248449288af118623140b487ef03b607742ec860314f61bcc227842f0c2a110c349808f14fa1784573806b0786039430683fb114a0ed4372402f80a229cc0b487ef03b607742ec8a7d14f2002430188970d8e0b0414b86e10b12148429281150b6626ac4c489870ac614ac09482a30e3e1394273851f0976017c06582910cda10ac22288f7014e18dc018802f12262aa2028c71f00b629d440f86ad13e202c402d8a7500a2207c35685c70fca043c05540b190e602a653a865912a2215c44381810271016e53e86030a56016c05980b101520294193805114f220643cf800911ce00e4290860b138616cc2b181690e32147c4de84c9098e23fc343868d12922204105405b8166016c3cb89a1001229e202dca73064e02c4059841508460a8c094852b14f21e7c00488e70072148430585b3087e158c053805b0c162a542a5869880b7016c55640b394f60e445398a7b085e0c9c3018614816329f453980b1139e0c9c4578a7b085e180c30a40b1815204fc4928927124201445398a75103e29f445788c314f6186434989f1047902a61228a7d064e29cc22880a914f21e7c0048521115e02c2054c45114e60c9c53c80a9007202c2054c5b308ee14ac1d18a73054202a41588a80816329ec3018a448157207c4f8872b025d014653e8a7914e602cc05880ab00a102ce45780450c060c9c4d540b194e60c5419e8a7914ea1ab42fd865b038600243cf881b09e61a24058820b07c502c63068a7a8157273c21084231356011453c40a98a5604a405a8562814707fc23540a1992207e431088cb0cbd027e04182e88137164c2a4406b94ea19640b4857b0bea078453c86e700120532014ca7300521fb42808a77025229f404d853b018e2812014c501005229dc0448295025211ac53e800714f20024044806b0f9613342d981e1115e1482029ca7702520a5401a805304f619a204ec93b0e51026e2808a7702d20a54399402994e629ec1f284b9011e00a42d783c0805329ec04d80288117022c53e409b939e001c2808a7714fa23444ca402994f629cc04784b907ca0b2c04d80290a0229dc14a816506821c441cb409b94f610ec539408b83c2022c2c2409988020bac176409594fa07841f1808b801229e2043c53d121d02161558a7a810314a455e4075801201d203fc79f0012148203dc29705b501d6188852080e329f400480698a4a0114384406382d61c4c141405f94ea25444398a7506f627c411e40598eea1da2029c007052e29dc08f8733155a059c13d81b0808f025c09384bc808b29f400488e6808715d42eb403b808629d201cca7d0f3e002445785848057020404d40278cd220740d84025852e29dc4288732801329342e8802b0012009430583a0804b0094502400994e600e443980250012009c01c8873005629345398a4f0ba200ec3db89510d0222bc2b9832f11aa082c120400994ea00244578680807729cc00380870576023c14b85af0af20164050808d156e01a2013cb2d004a009c53b8a7b00a600e44578a4d14e6)) (q (ReplayFast.packedGroup 6 0x1453980071996337c0148003192231fc0fc86210c7a08e442f80ef001e21cc465824b0062342c0db84e30b46387c53c80cb0d4a29dc09480f31cbe0a5c6c9853b0a1202cc0638de1056204ac0498df7023500165398a79019629dc094829704f6014c29d803d086600942d989130106170c06383cc800729cc15d80ef01960a5c53c8009000a00740018a730576001400e861b0029000e01888df0d0a0a1c55081730f6a078407b8095022a0b940008521018a26042d98003002e242402a855d0512008405d82d905fa14cc29b80f509d228641cf806f06e9005653984510456040c00a8066803b29cc14b81db02de0a32002ca73006215e4002807b02e601045398007006200142a38c7d021a003c53c80ef01961a9405a878701da342c43982bb0dfa332c0048bfd1212086442f81b7147200745398031000a2424007887314f203bc06586a50f0e02d403d85b3008629cc43982970c1602ca021c9f111ea1ef406a80c5157a2604073401d8a42170c06780cd0c1603541ad8c0f00c2168c02180550176007417b84e9045a0f4c4e540439c3e369c4f8802c8083101c081402d94e624241fa82971392364c0208093157606f40cc8086804329cc48482890aba01542bc829708d6020c3da82d905fa116c1ba400594e6003c53c80ef01961a943c380ed0af20a5c00481e103ba09e404a81150a42035406285b3000a29cc0ee861b07a100164c08003121202ec01682d900aa1574144801d05d60bdc274801715360dd43d483190a6614dc06481ff01861f84235400394e616cc00780ef012a031406a80cb14f2002408a81e1000e1a943c380ed0062342c72f86fd19960a5c0148cdf00da260463e8bfd0fc6303c0fc8219022601840f1824b142a07cc0218021132633d400181f7000a248a010cda706ba387c3308a1101e2117c03c889d0136055456980e4802f29cc14b80bd0146149a007ca7301de032c14b8a79001203742948031001e05d415d807b050204540f0832505ca148400b80e903fe228a007ca730a52003c02280ef0062052c14b828302662bac15f82ad14f203e423b804b00b21434010405994e60bac53c89f1092602bc1c0838301720bec4cb814f02122a1c32b85bb02a1012e53c80ef11be29cc53c8133052e052c07c800f00c61b1418b8d930282369c07780311a16001c6658c910472051442f8a390ce60b240ae82b100d61ad45478043077a04bc6f08a0f028604e470f889d08360eb44f880cb1cbe015c0258873019629e437d814d10e2049419c84c30c8d012e736898f0b02219c6ff8df7012604aa022ca7308820232007c51b001d00865398a7902660a5c07c847700622bac15f82ad02b2056c08486570e2a13a4010801d05f2173c1af8099150e07ac1c180590635003e5398a7901de11dc294800f05d6124c05c88df132d003e53980ef052e052c23b85ed01960ac400782f105de11ac095809112760ecc53980ef052e0ac4003812b12760b9406e803115d6032c02288a1016d011653982b1052e11ac0958083087206c43368044801f29cc294849314e603bc0188d0b000e332c648823902ba0ac4007815710be28e466f863d1b2601340a08da7052e052c57582bf055a17b402e85ab159629e407c8e1f026614a437e8bfd121211ac09581bd011e10e41c5804b1bc209542cb8413131631f41f8811d0d6a264c50789e502aa23a444e841b02c232440188d0b000e332c0148cdf14f2195c35583b1181e39b4135815282c30424336899682bf032c53c800901ae016a007ca7301960a5c007812a829729cc07780dd03c2076c0ee866909f20ad429482e502960a5c0af80e903fe228a0afc0cb14f20024290414b94f214a417288df132d0506539831f0282116c48482890295057653983270866180c06e8073091619a2039ca73006201cc3f7412f825e29ca0adca79019600241ec412f85c604ba099ca73052e04ca0a7c9e314e5052e1b881bc820729cc334809f036101765398007052e0e241c6814b07ea088417d82b100b90376539814f056229cc0be859f01ba00c4539829702060d5c57585ed09ee14a41758016829f29cc0778297029e0bd40ac88690379053e46f8a78821322840658a7914a603ec03a408b94e6078416e8108802f032c53c8009011604544cb401394e6004c00b81db0211040e2fc82bf06ad032e06580ee801729cc0188d0b000e332c005820f0052040c2d141498bce1c02081cbfd0209040606f8a750ca6053a04dc09b02060402046c5ad0a890196046806481cf039c539403194f20b74004814900620f8a0acc021003a0bac2ad41558c9e1d5c0a1415385a60752049c09314f9053e2328a7c829b075c53e41498d0229ca078c3db01e1051e22b8a72828b24a40fc82c918f9050e223857714f500666658a8f0032161a0a0c52906ed04fe07780fd01be077a09dc86102b104e654783da820337dc2c9810081e703cc14b8a7281e702c4079411d86ce250c0ac41119192235429040f19bc629ec1b4815881df29cc53d843b05de1d1a073ca75057609ba070cccb0e720812053c87b014e041a018c0d5018a00c2053c0ef01b20472018c8330061011609084bc807327245198a83147500c6539868101961cac4398111006229d44a88373126e24e453c800905ba1b4440d80f101c214842d98053006e) (q (ReplayFast.packedGroup 6 0x36065810714f1002e539800500620a5c0048191000629d435380cb000e29e453d808f0b5e041c20c82c30d4602140324009800629d435586a7019629e400481e100b500160028a7911be03ba002ca730002324466f80071996000c606896b0c7a00c46858af503e6217c51c800b14f229d44128e1f019600a40048e5f1b2600140068de1001e24e449b8bfd020a00446fb801301aa170c06888cd1c1a191400a8a790012000c53a864501e627ac37d81330e2e1fcc1ca4015827a04cc38b8036802700040028003001e29d4009801501b60d6a00ac15f0027000c53a80cb14f2036407588d300e900460078005000629d40658a7901fe040400880fb0006040453a80ff000a003c0658a7901aa170c46784fa802301d40d988d301d5003e0018a75019600044398572801b0014000800314ea003407d813f14e60a5c003808f023216bc21d8a790012044423586a30efe0784032839707f20f22006c0050002000c53a8a790012003408880cf019a0d6a006c0050002000c53a80cb0ae621f40018a75019629e403a815f11ae03aa002c68114e500060028a7314f200240658001052e02c40018a75104a149406a80c500be29cc0068a7314f2002406580010a4a03140018a7501aa0dec2198297038600cc0e484530aa9003653c80090196000429280c5000629d406a837b01de148445085b30c1617ac14b8433080e030400681490242022457b87a8801b29cc53c80090196000429280c5000629d406a837b0a4216cc14b81b10182020c0a4400594e603bc53c800901960004290800314ea0a5c2198787080e15e429280d5018a0dec4a88873126a234c392846900b6012401f81c3000900062038001001a003c5398a79019e03341e582970165003e53c80cf019a000c53a80d50392070c0d88579104a07b43fc87b900750036539800114f2033c001800d075204b405282970162005c01d400194e60044007800314ea29e44128031005e0144034801314ee08ac4a683550b8e029409681b1000218fc4f8800314ea19644a88a7900fa1842008ca73002210cc0564011806229cc301800f05c218da007ca73067a003c219859f06c61daa007ca79001a00440458a73000629d453c8825001200bc028806914ee19644f8807d015602a2001c0ef14e6000c0658007052e29e401888df024e003c43880f70b8616cc04b80f3002a141c28c84c0802b0a0c28a84bc801f29cc01880030042078453c80cb11be033c06680270b66170c007807b0c1604d427581af0609003e5398a790042033400780cb0006237c0f080cf0062342c00388db19be04344188a391996107413180270b66170c06a85ad0b4e049c14b892f1bc2007c00d8c9102ae18f44c585a3002a020c112846b00ee364c00e8ac306bd0056539800f0062342c00380030042078400c8a790196387c46f80cf019a009c2d985c301aa07b40e48127052e24bc2758e5f002a01c417289f1007100760038a7911be006c72f80311a16387c01180cb0052218408e845f00f222740a189810942051c070401594e6001c46d8cdf1996055c31e898b038629e406585c30c1613ac01281b1003a045c098830513f609cc6c98014804f17ac3058477016a11ca010c00314f2237c27581270196002429085250b66182c25e401994f2237c09380cb0012038c05385210c1613ac2d984bc801f000c0078018803b076c0b185e4803329cc0038a7702460a5c13d811f006a00f429d81b10cd2062c041802a801f1c5c00180cb14f21a9400c8a7308661c5c4f88877003a29cc53c80cb0d4a037c43b800f13e2036436b865701b6001c00188db19be332c648823910620ef40188d0b147210741078d930f0210cc0938e5f039e0eb438b86fd052e00a4305887108e237842758955097e16cc1788021038600c400980408043034c63e80a10276232c5fe8a1513261184250815504c201e43bc80811bfe08ec6fb8c0f056e0e1c0a4401d812a23d419580728033006430580d500ea16cc2f5401993e2032c53c80090a4a170c2fb80cf019a16cc239847712a9005600388db19be332c6488239106228e46f0841d041e1e040e783ad0276218422f8079113a120c0a1400f8006032c53c86a5024e003c087807f0c1616cc27584bc801f29cc00781dd013d003e53982bb002a29cc0018a7901961a940938009003229e406586a500221b7c0018177001e27ec4f484eb026a183c182401980f6078408a85210b6613ac25e40158f6a186c140400f80060b940008127003e006c0658a7909d606b401c85b310ee01d2002c1370361000e53980071996000c6488239001e27c407980ef0dfa032c53c86a5000a1c5c6c9804d002e0064539800f000a1c5c4f88297002a036c06c81c310ee11cc02086d70242031c15880be802b29cc53c80ef01961a942038433052e002406b807507c6016c2d9860b038a005400e853d009e2af200ec005001e1c5c42540199c3e015c018887310962ff44848d0b11ea267c54181570a7a275c1fa80c510be260451c8c0f028e1e040858849005a369c00c812901a600f40638885056202744994019800e00c4685810b14f2032c3528e5f01e63244665802919be31f412f8461003204e422f8079113a050c04d85f10a5a12c411d401781fa03ec06a8472802b29cc21982970112244c0198026800b) (ReplayFast.packedGroup 2 0x2000c53a800501962172002c00314ea1aac35380cb14f200142d981c90b8500165398001000629d4065800500620a5c00481910d4e00342b9843d00161aac084800f14e6001c14b891708ee14a428d804715322af2007c00314ea1aac35381c91409))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080090000000800010000000000400a0008020000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080090000000800010000000000400a0008020000860000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000000800010000000000400a0008020000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 77, 87, 101, 103, 114, 156, 175, 204, 207, 219, 235, 250] 0x4000800080090000000800010000000000400a0008020000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

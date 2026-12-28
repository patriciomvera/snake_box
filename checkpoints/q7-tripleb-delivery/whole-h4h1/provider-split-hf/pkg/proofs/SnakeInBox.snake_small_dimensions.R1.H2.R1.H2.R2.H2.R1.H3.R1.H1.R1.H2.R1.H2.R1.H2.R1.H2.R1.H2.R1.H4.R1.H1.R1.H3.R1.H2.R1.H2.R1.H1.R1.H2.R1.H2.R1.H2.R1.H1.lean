import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb215c2a853)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11518f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124818)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433827) (leaf 0x129822))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c658ab)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x122814)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6d05a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39471865)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b324a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12589a)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11a804)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea394628a5)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec5b8b3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc9d8c240)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32462845)) (.fork (leaf 0xee19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3384f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11d88a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12e25449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2744d895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb5d64234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd55a3246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 10 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1141bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x120810)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xd219c32829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x102a03) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd0d9a244)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ca38c52865)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e80c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12681c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1c62ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121892)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5702e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043c871) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4d62234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd45a1246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11f80e)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12781e)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43685d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbbd702de)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635469853)) (.fork (leaf 0xf61d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x105159) (leaf 0xc357f2fc)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1941a825)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x6704e)) (.fork (leaf 0x17e2844f88f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbfd782ee)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a88d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11018f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4346)) (leaf 0x1171b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb8569236)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x122894)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c678c7)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x121812)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5602c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4561234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x123896)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4d82302)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xea1541a815)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xba56d236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce18c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x10f18d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x6604c)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbf57723a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233464851)) (.fork (leaf 0x1021c43786d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10d18f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd5da4246)) (leaf 0x10e1b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc6d8623e)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2f45682d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x120890)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb956b236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a29451825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d632c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10215d) (leaf 0xd159b244)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668cb)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5b036)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11d80a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10e1c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744d895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12789e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcb58f240)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xee19c23827) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcf597242)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x102169) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc05792f0)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110a1f)) (.fork (leaf 0x17a2844e895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e234466851)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11318f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd65a5348)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc758730c)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c52b438787ca13ba1c0ca5d095a0aea194c3291db50dfe1948ed8866f0cdc52f437d8a0e13da1bdc4f7154e13b21bcc88b110221b21b6c61d0bc90dae28384f086cf0e2c530433b8a1a13ca19bc31d15620c7a19ac9e113590cc652a84ad05650cbe73d84471cf90cb6762851d1d8d0cae4358b1510d10ca676a81a51dad0c9e3b4876702d10c464688310864728bc53843158eca1d8c0b44305860a2982188c8cf02d1060e0c18a54861f0e24530430b914622945384309871a2982183c40b15621032182c92d126a297c1708390829f053c52f4303886e2ad421c430190ae26b215fca5d057e2acc15d42bf857e297217dc1a50a710bc61de8a5c85bb13c453242cb90aa0b2640e886a80f7101c207807b088605aa162ca5714621e1215ac351069a05aa159c17d14a90ac645388a102dd0abe1ef84f88557242415542ad85fe0c040b3414f829e238c155c90d02dd0aa646188c702d10a9e17e82fb02cd0a9644e8a5c829f297c46f814f11c50a7617682e902cd0a6617882ef02cd0a5e1de8a6085270b14165816a85233bdc78341e783ce351a147c1e71a890a2e0f38d428513079c6a0428183ce34fa0e0c1c118b109c60e08c5684df070462a42678382314a12ec1c118a1070e0e18c4a84b7070c62442598386311a12bc1c3188909560e18c42838b07146164253838a30aa128c1c51851093e0e28c26849b0714612424b840a2f2a11dc205179108d61028bc6846708145e2422f83a62ea20ecc1d9173108b60ec8b9683cb07945c5420783ca2e220e5cb7b040e072c5b64223840e2da210cca4b1069085652786be8427285c2fb877084230f14068420f919a29841db8388841b0bdc0b3420b94ba12a4104c247056d079e69d80011a79075e0bc8a5483ab034401380d6839b25544ab8168838f2e845d1808f8bf2023c52f41c5984205dc61141c3987e310408ec11d0d7a295a08ec11d14a90706626819b189d03063148a58817b02f45fb400b8016301c5fb81170016080c1028c0701822eec5e58bdd001630245f28bee822f2f3c5498bd081832fdc5d88a8f1765002e10480c1040a2f341018bbf03ce2ebc0ec8b9f022e070c0e281c7039a07040058f051e062cba005c00b167907060e08b4a839b07545aa41c7839a2d8a0e2c1c716e5070e0e18b82822f075c5c840c1840a080c0e981d903ca2f845f18bcf17a22f2c5dd8bbd17622eac5cc8b8b0182072c0e28b6b16da2d9c5ad811716b103065bd8b75018108265f28bf2840f081c5ab817116b1081e0e28b5a840b2f040ca8bc28407074c0f38bac83a7080c10281d3039607145be8b7f16ee2dac5b68b6716b604445ac420583ca2e32101c1d91735079e0f381e503ae2e3a0f3c1d9173907965c28003170d07665c981751729075e0e181d31701070e0e381c316e1071e0e681c716c107360ea81cd16a507560ea81d71e063c0459641d780162cea0eac1c11691074e0e181cb16dd070e0e381c316bd071e0e681c716a107360e681d31e023bfc59541d380162ce20e6c1c1168d072e0e181c516b9070e0e381c3169d071e0e381cb1dfe3bf459441cb80162cda0e3c1c1168907160e18b4d038a071c77d8ef91649071e0058b32838b07045a041c38386071477e8efb164d07160058b3483872d0c0e0ca4d167d002e5248b308013002456d800a837b002456c800a834b002456b800a833f002456a800a833b0024565800a800f0024555800a800b001454080068337001453f8006832b001453e80068007001453d80068003000453c800282ef000453b800282eb000453a800282e30004539800282df293c5258a6c82d729345248a6a82d3292c5278a6882cf29245268a6682cb002c523800882c728e40054153909a001a0a7c849000d052e42180068293203400141438dae001a0a0c6cb000d04ee364800682731b1c003412d8c36001a095c619000d04a62e98006824f173c00341258b96001a091c5c5000d04862e18006823f15e400141178aee000a088c575000504060038573000903f60038571000903ee003856f000903e6003856d000903de003856b000903d60038569000903ce0018567000103c60018565000103be00185610001037e001855f0001033e001855d0001032e00485550015032629a8008818f130c00440c58982002205cc4bd001102de1ec800881630f5400440af87a60022056c3d1001102ae12e80048153096c00240a784b20012052c2570009028e12a80048143094c002409f849e001204ec24d0009026e125800481330854000408984260002041c20d00010206103800880ff080c004407d8256001203dc127000901e6091800480ef047c002407581fa0002038c0fb000101be07c800080db02c4002406b815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0a50009017e051800480bb02840024053813e0012027c0810001010e03e8000807b01d4000403b80e2001201ac06f000900ce0368004806301ac002402f80d20012016c067000900ae03280048053018c002402780c20012012c05f0009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x130469941c7838e09bc08b8c3704b1071e2528c62813302641338257049e30d204cc4a518c10226119849b038e08b410382230985020e04481770106026420384310d4e047434c434f8a12147c28d834e85e3218442b82f1061d11ce7008e0308e613ca2c8c1750bd217922c7ca6105f20edc1c441bd837a290226ec52b09b9162e24089b1096a297207fc17707c6041407f447b82ea11ea1b5c36b14c910b6222842c8013002452244158c4a10522c4c17506d913d61a18ab506890d061a38a8d0681056e05080a9081504be0cd84450232061c085812e82b3294c0ac8a9702b513c653284f5159213c2276c4ed14c913de27b8a648b0b1e3452b45818f12295a2bfc78b14ad15f63c38a568af7001c40543198632297a2bcc0011031067e0cf89ec8a9f06f42a74393872629821c8c39114c10e3e1c78a608aef1f2452c45758f8a29622b9c8e514bd15c64708a5e842b047410a42178002085a2b7c8e314bd15b600185d68ad706744a44569913e29722b3c89b14b915960bb80fe86370c6c52f431d863a297a190c32114bd0f6e0ce83da863f0c7c52f408582ea021201bc171006d05fe0bf8a5484bf001412f4563833604ba262c19f098905ee0bd8a5482bf057c529456182b2294a039c00300e505560aa8a528abf056c529415d82ba294a2aec1770d310ae615c8a5c8ab706f452042c18582297215bc2b714b915664ff8a648aaf0024522455593f229922a9c7cb14b115465008a648a9b27f4532454b93f62992277c4ef14c914d60ba85e4889f1f3452c44498f8e2962128c7c314b108d6004855283cb11242278a6e822f094408b8c1517ca302c6068c170cf22fdc5fd8be903ca2f3c0608bd0822f14d411a8bf717ca2fa408b81e48a9329643e28b010f91055e0ab8a528a8f02d405981668a8b1f5c2fb865287d30fa40b3453993622c5c4d444c389862de211ac23517fd0cb61968eca8a6f0cb47644535846a30020e3c1c71749126e24d8bb48a673a9425a8ea6859b20b447342199b5e0b346d8417982ea0bb40bc414b99c61e64672414994be08c40a4814b043114b6700890f1c05148e671879f19c914762ca88708a2707540b5450f800a05aa285cd210402347a27ecdaf115236c2279c91f14e113ae3c28a5689bb091c21d44db855a13e226cca5f05c20e6c190448d856212340b7418183022952269c2010fde2954259805703ad134608d8a570fde29521c4c38f15720e22025ca5d04c60ef402544cb8456146c20344c79216241c538437b844e110c205434f93fa231452f42c594ae182c16242bd895a04d423f420194b208043fc8a5484770dec532422f824a04a44344205857a2972101c6fb0dfa05a20e9c4b308cd07160b885808387110418341c190ae26fc439407580ea02640b340db81aa2a3406d40bd869e0d2c53740bb9b5e0b646d8400b898e132c0e081c303b230f40e2823b045e002c0e98203040a30746058c1f179e2f9405d8bd1181a18bc5d140bb97522ef405e8bcf18162ec405d40bd97962ee45e48bdf17de02f4601422f845e2f645f28bec84772f9411d8bef180a002c60f44cb894a319a263cc7918d5094e2528c6483b3094c2638235180a076411d8bf0898f306c11a8bff17ee30646068a95181508d60ec8be517d907960e58bd483b3072c1178bda839708d426384cb03b2079426181ca8997071c5d344c789362eda261cb7500b22dda260cd2d000e34ba25fcd67000a35a225ecd75097a35d4530827b1aed12f652e885b1aed0f2e71b83cb1c6912ee74d89c91d390cb61968ec70a163b12196c32d14c912e677381bd1dd1092e77780091de108ee1178bdf0496126c1018bba845f08ec25c81c7045d12e624d8bb8894b316c52c86ff18b9128e6ad82491ab112861ee807a893f04640c38180893b29540c58049056507d667181f519c9126e5d88097176505f66058c0d0d0a1a040b741798116021203bca5502f201dc0be449394ca284c3a889fe891b209443944858f2a1e4c1584483800209a410f8216890326c458c89aa88fb17c43b8447b919617b42f2447990ae26fc4d7447594be0b7c58e88e485bf237452f42db85be0b6c0b544739c02380c1d6892314bd11c653289f9163a27fa106c2f3041911be029805f03bd019e036806703bd11b64d58b03136511ae2798a6480972974149816b00960afa04fc33d013e0d0a233c247086111864a6894f02d1117e339816e88bb07ec529405b90c621940b4405980b6016452a445387c21024228c443088a05aa226c8bb118205ba225c8df14bd111e490892502dd10be4df885d135510b60858306884f1114085840c883b08fc221841b88762a7c21a436b85ca0daa02dc05b0b66297220bc6870d1229c220ac5ed0c9d104e52a8a5d070212b419882b702f202741ecc07702d50f5e5188a56807300e4529432d9d8a3b1c1968a1914bd0f0e25483c287ab29643f8875f0f910f4e28d831887a31e9453843cf90ba21aa15dc2bb14b90f1e64b8cac8787091c161437d87be0df2191ca2906450efe52a8183153e0aca1ddc30b10d90ea645c83a887733abc0cf8eb0875b38041a98e02875319dc4a443a782de209447343a585ca13c21d1ca29145e0c2a1c6ca61071a2b0c1c443a19ba637a21cfce41033a390a1ccc9e113690dfe768837e872b298417a83888717) (ReplayFast.packedGroup 6 0x46422283028dd3338c3d18ce48dcf37846fa8e0a8dcb1814275409997ca0262371c285050e055a370cd8d1b451b7e648818f1925168e70083631c0510e652e88a70b4510d621a8ab308711b763d3816e8db727243668a528db3094c13846d78a6214ac2a646d599723302369c50909f1067e0cf8a708da3255436546cf99c61e9c67244479c02111c70146cd821e103209dc57f027613aa004c9dd00111b2e40e85788d9312dc52a46c784f209cc0b3456794ba159c58982a48d8b16842b346c39cd60cbc2ed8e731d0a1a4a35fcd490462352a35ecd49105e352a348c4410d211ad6518860b058a04ec2bf46978ba6180c2ea8e210bae09bc34b46b3812e0cf2353c7910d4d1ac641681c08d5f15740b446ab848a106a354c4b1046911e623084788d4f1e5c53846a39bf2383a350ce0f1c4102e605c8a6e8d372974158816f107a15a234cc82710dd168e2d18a5c8d2f176c72a86931cc639cc74246959d4a12dc75346938b5e0f2c19485b104a60dfc1384691887e29ba347c79502dd1a2e530838f15760d9a2d1c68b162629742d189e105491a364368b0d10dd1a2e52e85a313c2159a343c2b102de209c0e046838bd614d233eca570d721e4c2c243a7828605042c2412790d6049c439414f94be053c15585f5074d19ee155816f104a15ca33bc50d09dd19d624382bc8cdb297c4168a27089519ae30385348cd327644db89b28ccf14ac29885548aaf27742ab46658492240419e466393b226e44d9465f94a6158454c815e8cb7297c114834d0641184615887a10c2119460d681ab0c2917fe2ff86710cdd192e2c381c48c9311742bb46478de21bb40b4464587c60f840b343f992b20fe45324641929614ac11d41038206046c2b2463f8de627844d44197903e15e20c8c191032e0ad21f4ca53031601040ac43e787ce0fa231dc10f093208ac2658acd080918e6122821686fb0df4532410b8216057231bca650a1206ac277462f8442085a316c18703160ad2315c13704a118a61fb83f502cd188e5298499021e05560aa8aa102ad18760c3818b02d5186e0fd83d48c33294c020818b0abd185e5328a111296152a30ac27d04fe059a309c95112a605a2308c30b0f360ac2307c9510c1b20fc2bc46039c1e38441d68df51bae3782300c4410a4a10ea2fece5d1ce1099e7288e2d04cd17e67038e188bdf128c6fb45e99bba37da2f3cddd1be117966da8dca8bc7081c6cf45ad9b12367a260cd891b4912f626084bc8b5333a467f45a599d234122cfc4a519a5166e65e8cd28b3332f466c449b893632b2126c24d1911165e6378c888b270934641450b98de320a279c4c30b5a386a261c4bf0b52382225fc4a30b4a37ca251c4a30b3e377a251c2810b363732140c2330a1636da119c207097e3682103c4a3040e08cc1408d508947128c6c542078986081c2cc8d16898712ec2cb8d00897712e42c98cea897312942798cd4894b12942618cbe894b126c25d8cae893709742528c9884bb093412e8c84849b09541268c70875324a40ce83a886db23442f581750eb2181c1b643b9947a20da0e5ca3d0e8d02660e58bfb013212e460942558396095424d8bfc865b0ee419645b3877216ca2d7c5af0b65178673c8e8a8bbf39dc74545dd9cf23a222edce771d11176672b8e688baf395c73345d59c4a0a222e9cdff1c2917466fe8e148b9f37fc70945cd9bfa384a2e5cdd31bd517266d58dc08b8f36b46e045c59b56370a2e1cdad1b85170612c8d9483cf342c0f345bf9a1a079a2deccdf19e916ee6708cf68b7332d4664400b801632922dbc00b1945072e2db81cb17ad16de5e98bea84973b7c12542719dba092a12dcedf1dc5094e76e8ee2822f045c64641d9822e322a005c1170016323a0e3c1c718e5045e2db825304e2096c08b81d9187516de0e38c768b6b071c63a424b9dc2092a194ced306510cb6761832c8b673b0419645379d7e14da2d8cebd0a6d0ee674c83b88b5f3a5c1dc428f9d2a0a3a1e5ce93051d0a2e747828a851338cc144426f9c6209ba1cfce2f073e0f2c71d439f873e391a2d6ce050b5337bc2d2cddb0b3f37242cdcdb30a17367425fc4a31b0d09666ab825884af355412b424f9aa6093a25ecd4f0465128e14084bd097e35342518d5c897f12fc6b544bd897a35e20f3cd1d03cd08b668d822c8447346411144c19a2a081a140c59905021304689850b1a4513062608d308b3333f42cbcce70b273344279ccbb098732ac25dcc95094b320412ec24d18d909566088098849b12e4252825d04aa30cc607824c894b129462f44b997f2126e5e98be681132d9c044429196ca0222125c291049612e4776424b84963bd2148c291093612e4775449b84963bca1dcc3b91d5a12ec75143b987723ada147c28f1d5612ec750428f87723ad2145c28b1d5212ec74f428b87723aca144c289079638fa144c39f1c9509be13783cb1c7909be1cf8e4884cf099c1e58e3884cf0e7c722425984b2099c2518d6484cf12fc6b94259897a360212bc25704b2128c6b14259897e35c212bc4bd1afd093e12782570946358212bc4bf1add093e25e8d7c846708cc12784a31abd093e25f8d6c846712f46bd41e783ce08cc2858d2a8467130469c422d851e08b42858d28845b130469b42238516088c2858d268447130469a42078512081c2858d24840f))) (q (ReplayFast.packedGroup 6 0xc7c54583208baf28442a845bb8b76333466d455194ca152c58585508a2703042ba409f841a0edc04f851285130a242ec424f8512175a111c223049d1dd608b8ca08bb31dd42ec44f38eea3992133c39f1c0e387a12cc2670d7a022429984f284af095c35e82591b2d1dee12b8d928d93095c6c8439f873e1dea137ce2304dd12d625a8a5d13ce1b220fdc1fb14a5104e3d58412901f005440747fb81e21fea34ac0f312aa1a523a3c6210e8d19061fc86408e0b09cc1748704903324b440c482f85ea2982085c10b14a51d0609e87408d6b1ad452b46d190ba1b42332c5310cc92056118896b021e147c203460f919e183a081c131020518be1f082450c5d09d613a881484c30fd413042db915a0b6c45b87828ae315c452f46e58dca295a004c93d0011120e1f082f3048a120a2cbc5b50b2d0d1617083b3048e0d12385c70b14ad125641689bf10d5123e24a848f14dd20ae50b854c905328c42a643f387e20fcc0b348218eaa152a40dc055056d20662fb882d144e23a240bc1db021e294a40ac3f10e051ff63fe8e6290273884137481180aa00da407c6290e052036248843f081d1d463a88a649017252c50885508ea3231450b87510e29160e46285828f671a942ae455b944a156a2c1c1cd142e1d443d943ed87d60fb40b341c58b060712404c0d7150a03622eac5d50bad097612e849b078e1b7c63e48079c1620163bd8e1d073d200e3ae875b02d120066068c0b01c51f8e03187e288bb296422e87ff88922c242ba47fd8eea1a866fc86a104dd1fee23088230af11fe64ec84c68feb297427e47ed9b5e2afc6d845f98bf2099a3f3c3c500ae03623f1c06903bd1f8652c87e90fa615da3eeca5302be2a0c0ae47db94b2094457985528fb315fc57c85808fab1d3c304868284f709ec52e885a83c7029c0b5406583ba01940f147cd94ae33340a58cd719d91f2e74283ca893f127c52a47c980d613d23e3c50d09f10bbe26884d284c30bbc10e82610e05128628d822909411f166798ccd19ad069e37486cf02dd068e0d181a714dd1f0e04a80848f7f383c7428e211ce609bc3dec7751cc51eee12383408f7312b40eb47b7955a0c723dac75f0f6728c450147b182ba00bc1ec47af845205aa3d6c7f109d50e0602b83808f2f29543cb87ab94ba295402684ad057600ec198464f8fae17dc32747a18e36000c0b5479f80060d740b5479b823610c23ccca5502fe2a140c0479780ae104a3c8c2d714dd1e3e01280da818b1fbc52b40b181620314537455f806600b42af478d81aa0174068478b94ba36e427e415390e6049c0a9816e835324b449a8a5f05c20e4a0d0cc91192606840d4816a88bf19c422f40ab815605aa1c3ca650a0e0e1a3c4ce6b0bb616bc1948e731d0a0f2c2d8837f0e451e1e034806303b51e1652a8119030e05fa3c1c19b02dd1cae060844e8d2f24a44998a708d2b08c42db857885230a4439586951b7e37446dc8696838f14cc63f8a5514a631ac36f81c7190e326a361c2910d851a4e14886928bab1cac2ea42678d2a1cac133428b85220a2a1cfc72b073d16d629985b4897b1af425e42078a661af404482071b49093e35e824e897714cc04484bb1a09095e35e82568b831af42e0477f8a66071a126c0890a66093208bc533022d128e04486bd0a66128c6f842338a661af404482328bc7022429986bd0bc5167e29980890b3d12e62998089097112fe04486bd0a6612fa140c0890a661af41408dca8b27022429985928efb022429984bb19fd126e299808909350976299808904b90956299808904a902662998089013112962998089094a33622dcc00b0b7117be29986bd011217ba2d7c2910b5d0cb6148832c8b670a442d9428f85220a3a1e5c2910795176634a85d88baf1a542eb426f8e5609ba144c72b1c4e0a223bdc6951ca51dd634a8e548edf189431381688ec724cc2ad4231905e08c452f47598c4a189c0e6475782ce08343a4c24506791d1e3eb8746805f055c017815c8e8f1fdc37987ce8ae315c4586856e8e87232446581688e8312ac08d81d68e7f028c0b5433794be0b8415a833686bf26942ba435786ae0d7c537473d84d209b40b3473994ca1d7c51885548ccf199c39bc75f14ad0e261c48a608cf3303433c8c0a8dcf297c6ec83ad0dcd1cd673d871b1cf91cce4178317011e112a398c2191b461cbe6c18d8c8e5b36e46dd82191b0616b238fc3290b620dfc391470b8afa2c1427546e58fe21d7437245b790aa21640b441d9937e26ca005c5330b6e076463e86bf0e3e002a0ecc1d900151afe36f8c688d2b39341fc8e4e8a6730bc0898c30852314cc52e8ea70d2a1c2a044c0890b2a0a4235ec6bd14be1afa395ce2b126a38a2391cee504951c7e0e381168cf719ec52f45f594be17d449282de8e3b2994295837c8e3726344c5816e8217061c08544b7896e12ac4d94719847e0d341a04717848e0ecc1a3471594ca28c42a64713946214c41a3471194be20bc2fb844a808f00e402380368e1f12ac23f46db937e1b6a386c87110e616544e481568b1318142c4470b93c22952384c9a50aa91c1e4e4886c837b270c0de470584421c0e12182168d330ac434c816e80fb01f40b54701823a05fa34bcdcf1bce37e434b46ff856205bc41388728def0b440b54009945a002237ac32f1d091bb67378e808dd7) (q (ReplayFast.packedGroup 6 0xf1c2cd47839c02380c2d187828db31b644c4c28b130b14dc1bf4983923e15aa3c1c9250f050a8e52984990546055a168cdaf05a236c2396c72d124124be508892e92fb167400281a68523368c1484909998624224bdc76114ae25e652c88478fde211a4bbc00502f925a63de8ebb12d125d61118cc31a06242666687cd19ae24224b7ca11140525ae6818222810f021c04240ab868e018405549699ce63a144b3c3cb0e3d25960768a6e92c3294c0c5803102b10906120821692bf018414943ed8a12043c24c83ed080d256e059809501a11236158848c92b3163443644559cf6115473e48e59bc637d43d588e51c15178e2f182330bca254e10c8d8292a316b42f2482194ca285c4104949839a11c24a3c1070ac92516503854c90731d7441c46ef8dde1aec444460d80b6183241cc6091071208e101879e8c1b208c4a6860c9287208c3064941851e1c7a022c5f7008924f6496882d10d5237e196853711bd24ee2d1816b126338041ae8e028f3f26fc42b89b48e5b366c52e8d8f1b461cb2223ce011c06168c3cf84468b1317b42c4492f905a112a2cecce311c633920e2c59d040607140b4468d85ea08ea33bca6505d619da246c68d0b1a1232427c10f109d195632a859502ad00de01c80369257178c2f245699c020d6470142a594ba0a945718568924f169c325474f8e9e162227dca6509f6148427b48e5875a375a46fc32906fe1b622d8c5b106fd234e27d850114dd03260648a60909f147c50884068f1307ec2ba472391ca1c8a12ec8df11a60972044c84f11be234c0444259909e234c46f82588eeb23943c44291909e239414846c391ca1b0a349c8e50d25179642785e4840f237c4698775040d12ee46988df0975172e42785ca8743213c1d0424d91a60932251c84f11a6237c3ba84a28bc7234c46f85e28b3f234c46f859e8973234c46f84b8897f213c46f88d30eea12fa2c9c8d30b251df646988df0ef9126e46988df093502664698098878f237c1e344a591be234c25245b991be16e2005c8df001632d466545ef909e237c46987750bdd0ca6472832886ff23941bf4921909e373a48ec8df1965246e46f8cb09233213c6e849178a3e14242a5491383ee06240ae43998de626fc4a58857073119b602d87fa808b24b43364037808a00da487c36707272a441c9468f8f261a3a486c03f1125242e0878509080d0a062a3830e81930edc1ca40b9881602e420380c9081508ce46f884f11a608cc2f288e705011c7e47285b30e3d1c6e1fc870e88ab11540ca871a921333bc65c859a889b06542264907804a0b0a480c1eb14dd23fe292852f107916962d2822291fb27244d548f994ca284c41048f594a6041424c8156806726fc4a589aa804f009c01983be83c701ac01a81e291e3252c0ec4457821e115a476c52b0e6e2992473cd990fda366a472cecd0a623b3a3e2ccdd0f890e06158844d14ba12a413b824707660b020c9c38114b906460c881930179195e3298adf0cad08be53080c1077a0e32094c22f02522c5c43848e383e607bc0b546f98df204dc52a48e194be209416f48df994e32a43b0ca590ec2295a1c3ca650a860bac1c3446b94ca11ac27648bf925a22fa458ce0b116123763de8e728b5316a425e48d78bce17e246aca6107222af41c7425584aa234e5e780c117a123363648da685bf297c49685f705bd1b3624386cc9183217442f81688cf30f942a182f50da511ae567846a84ab095404c867917ed22fe2c388708f3718a4123879a917b1bec2ae48b5812622d23c1c35d12421e0a3d7c16b045201ea12fc7af056a097c0b548bb86a2024c27a48b994b21f5c2a4425f88a2097a45bc22319da340a16dcdaf05b636c245ac36309e922ce17284c29163201472f48af867a2b0419f46bd8dce2012299c0e107b5130e15a87190686024c0b5439f820a101a044c775073e14cc35e80890986387a111c775044509663ba8258897b1dd425e422d8eea08b22dfc7750b7d079e3ba81e684671dd411945e38eea178a140c775050122ae28d810f113f10145668406913b059c082889c8f071e0c0b5489d8c8a1144183489b846e085a449c0b500a200da03cc24709ba01e421845038a06153a030c34700c20cf2448c52b0a621562445c6210fae1f3a444c94f0f65221e086844508191c8e6f08dfb0ba617542ed85af06521c8c1bf85b107963a1473987bd1026383c30188858a5a37b236accf10f8a052c36a487f80ae036a22bc51b03b9115622a845702d521f66d788b71b611e8622b87a08a0b14142a7487b9b5e36c405d86f68cf703e407e867a90ef00140b747a188aa1e8243acdaf089a36c2430ca5d0966015c15b485b89662972429c51f0a0e15623bacd1103f6343a08bc775022e21446434117822e327a428cc91192631fc5528c7c909f371c0cc8dc4909b189c32546af8c261aba425c51f14220c7203fc1dd00fe077a264c51f09921562424ca59108f1bcc3ed402980522116012815e9087028c18c42398472085a420ca5d00ae0ef415b483d831a062453748398bda14d20eac3b703a910ce0e984b3048e2b342194837804e00cc0bd483598d6165c5298c9b193a1b7c63e850a906729841de86c7071920c610187f10c421f3a3d5ce0b1c1a14b46f685e683330be453041938326066415a45d999c607bc672431f94be) (ReplayFast.packedGroup 6 0xa04530457d8afa16045848a56827b04f40d5811b128d187e295861e8143026c05082b8886b04642228434936f37b44728603100a09bc51c4281877a0a02480c13d02cd22a602b83bd108222a416148ad92961ed243ec57515ea154a2e2c7ed1211069e6cc8a5d0b9217146d78db110fa369c45686c9034e2226676822c90ef1e8c43b88e286cf289c3528901111103a66068c0b01d20d9a22cc9b702cd0e4e04c874117ed0d9e400845912c90a165308367050a0a841c94367850a0a841b34a3f92aa255c51f46b78d92292234fc6b70d3e1aba138c0f70d5a09c254ec9bf10ae26ca53ec3b304021fc44ad8a7c8c9f189c3274a9b8c42250a54cc7e90b092a4e46588c904062a4a54bc60b0afd2a5641e8158952727d429c42df96360b7a548cdbd0b95076642b81d8951f16a40a58966951b29941ef852b05b92a264b3859f029616a2543c82d12150a4652e8d8309fa36346de85cb052109061398240950b29746cc84fd12a12a0e46082f102ee151a540c547106529fe3b7894294fb1b1c4e84a7b925a161c1954a7992b6059a53bc857091929d6379863f0fae1d642d24a7394ba366c10c89e4853b0a743ad42ff84e60bfa225c08702cd096e2f68a11105a24b422582e1105a284423d85ed012e24bc12d88e88823121c087851b0821000e0d380030b390d4e04a84f484b70d4c27a424b84b6092a3dfc5db1bc21a4c6fd87be8cfb295c3f7874b0cf925964b28c0c8b5716ac426435d84fa078430a41a386ba068a536ce0b04dd29ae472826e94d31ba40be49eb8ef6369a35cc9eb10e919f652b86b90f2619f2533caef0715001e0038a7094c7303420b8c0a8ee3366c52e8d8f1242368c6c182190bf509c63a5868f0ee1094e1298270889f29643a587ef089d296e2f6844a8cfb0e2c577867c94a328ac2bf47cd8f9a25aa327c92d0b0e193a19dc67715a60cea527c0b714dd29364a68912949702642854a499b4e291e6de891c917b0bac3adc39b02510d6617a835886770bac19d44ed929e1d6c34f86b711790d8e3a5888a86b314ac27641a386c60d640d14a459cc239bc74383cb065a096c125898505163a041974a439b062482520c2e5017a0d0a41fc83f0c5d28b66fd8e0e924313042fd892109fa366c2d6437f9d020dfa45cc7550eb222e24b3ccb9199a12f2493c74b108d155e51985568ae72ba42b944ff8a4213fc278460d8df6183410149198d4a22243ed89018eee1dc241cc62510711e866718ce503ea24023cdce7b0f4239f2381c4f31ce60cbc74285e112cd0e5653083b307290bfe17f8702838b189c06781c48c3f004c007879a835306a453045bf90b2187c49342578b7e095a0f3c1e704ad17062df85c08653079c2e0425b8652096a129c32904a5172e48c85ca93cf24646f3491d9232379208bc117123908b6684822c9237327448d49cb85ea279a4c7c98f14c127064e08a58938b271452c492f925e297a1d2c3a514c9250e4e58a589227230c4a1490f9226294a33dc1010cf51fee07787fa8d2b03c434a44a180420074250474f87ba04d4243870e8e8328b452c46ef8e9a1bba382c5eb0e9d01160228a5e8253243c5304125824a04a21f0c3e10e091b463a08a548c5f232436842e385c618ba472c8e50dcd28fe10188c113591eb652b860b0f5928f628484ee88b709b422d4a3b85ea263a486c0b3010f0244043486982661df60988166897b1df425e445b8266243222cc45b08b205aa2d2c7ef0e961f3a25dcced0b49088e25d82228fcb21c458b88688ab724b44e1855a8b330f1c2cc455b8fca156a46fc3cb0516237a51cc7bd1cbe39cc7378e851d0228de1e5837e946b276c4dd41c7838e246a41ac835123524866dd892093b726fc37d86fd1182276a516c6210fe2272a512c2010aa519b637e866d040528863f787da943f29940e688208d871ef436148d38d22234a50dc3f907be208250cca5518fe1b7c1194a1594c20b841cd839093ff270c3f2876293fb08fc1a0495f848e257a36cc3290db127ee1db80cd0679234e469840e8a6f30340748c0a83b3252c0ec437f865a0a2c194853704b60dfc12542fd878a0bf2207c40f153210220d1c1a302d51fae3f5857693f3147c283844a93db1f5c3b7857491432094450887092cb302c075c0eb12c91b2e37d820311821b2a4f5c19b10f5178e0be85e293d313cc73949e781820edc1c449a794aa31fc36f84b88fdb31ac5298a5518fe1b7c4d3478b92421fb43c549e59b4617ea4f1c9bb135a27244d74517821e125c28b84068a231444220840893bf139c26781dc90b712d44a5853903b21bcc42b885a93b711844d949d790be200a4cfc3b7133d27567008e030d1b0d641b08a6e852329746cc84fd0521158e532852b0d1907be0f7856293a7255418a858903992746530854701912736683822c93971d2c3eb8576932326444e3c203138b200c3f887da93831fbc40187da90b7216c52a47498a56059c1538748937b326c48d49bb935a2c844d449b78e7a18e22ebca651296175a4d7c3df12150bf617e899e874b14341d2480f854e203c0b345fb9b7224822c8c5fb0b21269e28583c6934706ac0d6816684f709ec530499f812a0cf2246c92d091926760d686c693231d742c4498f876e151c1c447c38ebe1f6a0f0c5470f85077e0ef8a9703c126361e38cc29317)))) (q (q (ReplayFast.packedGroup 6 0x1f6c5758a55118a3a3401f81350956080424f849d05022c7c530814d10ae0fc40cc809d0436297c74683dd14b21d7c42987af10ae04d410187db0fe21fa43f9820114c222ac08782310442151c1b7839d072e021403481e900be2bb41e080d6810b104c1b4878d00a2059c0488085035a06ec2ac8a09141e0c2c3864413821e12ac0ed81f715da15041e0852f04690dbe19b8a6086d30dbc1b8874e84730ef402b878c84373a345308a590ebe080c3ed8a55026a12ac100849f093a24d419b412994be08ac455403f9d1a298452c8aeb0ebe234446782030fb6295409a814d050212ac100849f093a02744628a5f163e06644a5803f126a04a449a894b1d1a29643af82030fb6295409a814d040212ac24e87e90fe609ec13e827f0f3e0fc44ec854702ce1a5c5028559043602444d180848437210c1b041298252150c2ac82b5109500fe4a582811d1a2bac52a813514b21d7c46888cf04061f6c10084ab093a02743f487f314c2231452f8b1f033206f43cf885713b20fc401f839b04d6116c14e85410a7a150c2ac851f140a212c18c8a7110860a7c0ce836106d22a5201fce8d119e234452c820315d61d7c3ed820110ae0fc44a5879f137e0a0452a8135095612743f487f314c2231452f8b1f03320de410d8239032a0d8401f88eb069a0edc04a823f0a560d220a6ca5d04ee05321bcc6270c96161c1bc42819d1a121a10dc8d1119e1a7c188414d8826297204eca590ebe234446782030fb608047468aeb14aa12ac53088c514be2c7c0cc8a53026a12741408361013a11a4232846304362a0c1f8808b02990fc60bb86d102d21dbc02c864a829b295409a8167158601440a683be8503023452f409d81163a3452a84ab026a29643af82030fb6080424e836114c202740e6894b02e2227204ece8d14aa12ac09a8a590ebe080c3ed8201093a0d843f487f315162afc01f81770da20bbc0b4876f00b22974432864a807f26fc7468a610c2a04d401f8935073606f4140839b126a3a3430a84ab0a8611dc1b88559043628140b38ac300a216541d3809c85031c3c1f783f10ab22b0c1408a050b2a2bc201fce8d14c2185409a81290a8611dc2ac821b141628140b38ac3155200fc2ca8a5d15de0e9a578c3a714b92bbe3cf89d90d2d227644e83dd04fa086a576c3dd0d220c1a2a7c53d0a9d29a642686ae9087297c74684a1129629a4421831c95d729643af88d1119e191a574c8e30212076a11cc2b110ae2564343421b843608e2437cadf10dd211630e816b108a0aca426c85f04062132573c5590926147c3d74a9b95362962554ca61077a2aa2572c2d3155b2a840bd48f781820e4221dc08d06a20c72209ca5504021fc417783bd00ae104c21d8aac91d7299452c81bd12961d7c5188ae30ab2233c46888eb11ee281410187db0f3e1fa43f989d914e20e9c18585870b1a07042b58311104e19fc34f816e95c72b8c532406b94ba12cc02b806b10c12b8e4148b230e710a7614e8a60841729741d9820a95c337ec2e985d50bb616bc12585b107962b767428e730f7a204c1d68e0e94d3147c28685588e6f080452c87370fb511b64df846c8ddb39ac2798e730dd928865448a690b5126de2a18a60887729742548243056d089e21d816a80f705ac113807a920337b430188131cd6396c3de8e730bc20cbc4db45fd944225aa1ecc9850bfa2404145403b80760f6256dca55026a12ac38c849d06c3295430e816b02321e620d1c36103452b1604a8084956f061c0c5861d047e2b123e8ca590fa21fa42bb434394ae1fc4385406b956e0ae202ec06b00ba0d0a3dbca5f0f6e0c6a56cccc114ae337436a4ad7803e006404982b506852b56060830e95a727240ae4ad194ba091c1d98861012a1b1a567c3b3159b091c0304acb84f600ca563c09309ea01ac0694ac58156106a510c2550b6a321c4de89088c8f191c510471f9d0a0f2c38f492384061ffa277ca650a120f7c277491f94ae1fc435a4007923e1a344918006922716dc489470383322984381812904fa151a2e2c5c5045912f666784bc9587059c30a8892958301440b34abf87ba1144366479d8f3a184255ccd831509131616b84c48533003414c808b010906860d08a528cc3025c33080d0902f1f5c28d808d03f6205a0abca5303f6043c0ab4ab58ebe15520dec7df141606f2559c645083503962288691009207f407280d4944b298413b822e8e0729841db88d48ddb39ac7308e6f1d0e1bb21e3ce6b0e05088e12a85b5190e26f428583c7121232e466682228097006400d801d00951e4646087fb02d10a3e14785728877114411e843a8ee30ecc0268055041a02aa086c10d088a102237bca6514221bda167c7a1059e07aa37bc6130a95064e16c86f6813b02740c9472180ae289406a43bb8576027604e82b6874f215c1dd42d384021c82120c2f304810b462a18a6083eb07fc11a41eb99c633940fa859d03d60b4c3c841438286299c1d340bb8bf61dc416880bb0b3a16a2558ca5710061eb2556c5470f1920a6532875f10512aae3b785749553151c1c8482b94ca1d54415480b90162992552ca2501a124061978e80852705ac149804d05851bb638f828f0ae739ac19786ec829f053c1558572827f04fc4804721823a1c840eb4aa383e207b40b54a498356040a03cc52b00f1061608c81849473) (q (ReplayFast.packedGroup 6 0x4d43cc402d805a1e3a1e6c3cd095e08d2584c4b304112c1e52c822f0fae15d2582c7611346295c0008646960712044d5827b04112a6653288d115c51d9653285091519087e00a821e87db06b44d1821f843e0fb22c4c7650b1119e6328867887a7297c04583d290e30c7418d8935046221c22a7ca5702ca2a6418545198a3207e41ce854e88ff09ac2a1847e83c3005400981e08663015c198401f826a008c00f801b09560d8213ec27d05c50c5651883150aa90b6e6068c0b10021a0416d4b01896a016444c82088f471e8c52b47c785ca1f1a57fca65118a20aa556c45b02cd075e55681d695fb1b1c51c49539b3629742e185c912a61b2257dc6c715511c7e3de871e841329741d98208952f28c454b471b826a1c6c2434af994be11d42b78231109d2516514894495ef252c2404ac394ba0ef45614a4995b227321e7c9bf103e0f3a45cc9350d151ee609a87b8916708c445c45618ac2294a2e3c7d30fbe29c20f7c3f7149104260c3810903dd170e2e185c711ce369a44dc52b116508de6788ccd19b5028e11b889b01460d02285c2550a1525964b28be504a919be305893f0cdd29363eb85f7144e09c24bac76112f118463b0857687a314ec29f8a6e82cb2294451816507a2184228ec793090a1472367c6e90d9e1bfa4b2c83512ea1fb452b876112f125664b2849108591e8652e88570d3502b667187a103660c64056831a8f5b14c43d646ff856214764ac86fe86fb0bac1be444f949a14721a3c44f14ad026e04d80a3068d2bce64389bc95e333e44e6497599f225d2052ca5f02d60ad411f8321014a106a577c2f514c12bae0108023003a141c4754ae994b21fc42bb461f8966187a4c3ccdb19e126064c0898714e12b7629b897c8e3b29746cc84fd13c910a653282e50e391096212842903ad060e3f487ce822b04540c146598bee19622f8c7df0ec5117e22f85f0835309dc0d448ed91da22423e3c52b0f8d1b96298811d0dc9116617082f505f2175c52f421d843a1162565c30b14161d8a2b0c041031615822f8c7d70be12b0e52e824310c11eb608e87ac952b2a5452a4ab594ae1fc4305813a9557295402b8a5502362a5625981d69517161c49e48fd87f2118c47e472980b212d439481d6924f249c53244c98a621322543ca530932294c085862d056a010432f42c9925a0b222f8c5f10cad2a0e0878a52804b29540c5865f004a0efa53fc507055d16fe37e85be8cd723443354a7d9cb61ef2533ca5503160272120c221048106a61d981a88c73297c170865a880318e420086aa892b161c24a43c79026201414483c68b6f05a42db85aa949f02441b04a4d961e21b251ec5e1148928ee1c987ec8e3f39cc2ee871e869b0d3457482b4941f05ac20e4a018fde295a157c52b055d27fe1ef869108190c0e08d83028f2f1e5c52e40c7818e293a347ca570d761fbc3478584881704141f1840a924f252c493499194c20edc50a496f955629624a3c11902d5250618887b4927314ac17287188def299446486f6926709fc01b41d5812a0752493ca130a9510b621688c68d4f27644ee86a6914f147c26785588d8b29741e2824710c11a4e52e88a70d89174e6f08dfb0ba617542ed8add0d25248e40283ad1c15124e532894b092523e651888f89223218c52648f9918a252c4b748eb87be231a46ac247078a0d22463c16b08a2053245ec11d09d522e62ca829f10e122761188a868b4f25540e685a7019d21f6322894690ef29941f785430ac521be243842c90d717ac32b485390de21ca426c0c1076e2352023c04702cd1c3e53287431041082e09a870e81af035c105425d84ba294a2a4c5490aea15dc52a820100ae075c09b8a52909728f453248478d9e295a1a7c509069e2992422c1170efe31aa3a2ca5514a6063c3a2425b9196096a421c84514a51d3653e8a6086cf1d341b34831932229620a7c14f14bd116610684588bfb1d7c418413f827e2b0a24dc49b0bf9191e3238a589073248c52c40bb817629723ceca7f14b109c608082708e8f28ec53041c581de0712378c7550e8d033e067884c887710ec52f416582ca1e7214cc1ad053106f613b8aca828724cc0de41418282050a09ec3f7027916ae37885aa86770cec532435986b229923ffc8bd14c11fde45c8a5886c71fc41b147d9924e296227fc4ff14c9152e5328559163e152a3e1c7d914ad1e9e5008a648b0b295c53385848cc30804330479f8ffe2962361c7a710ed0fd650789fe85ff0fd417f469f918e20e233bca610a8609ac45e4655803a00640d0422594b21d543eb887c8163297c112834d063d01ce05880728ca7194c0fd86548ceb396c36142c1812e1d5a03ec40d00fa0572015c2c100560ada265c10f0995192e4a588f889971264265415582aa294a2b6cab514c9104e52f822b07a5104653289a30ced00fe01f8a568753244449c83a887e329643fb832710910f967408eb912810dbe1f2867486d3022c18d4281914e15b210dc39d072e20f20f4c39d072e1a420a6c229081d04a61ee816b08a208a4208407d805e01f206bc27714b9027602682b28123296442382030fb6080424e40858f86296201fca53119e231453088d114b2080c5758a55013a0a0401f812904363a343af87db026a053452f8857010a265c0e6858710d608c4455408594b21d7c46888cf0406) (ReplayFast.packedGroup 6 0x31c6c689210982378c2f487ab0d92202442c88710b9637ec708826f070a173c127867481bb12cc12382e114be0bd453282f705e6015c08d868f14ae1b1c10685470ebe03740b681611022084422d8a52842308044548857125a2a0c39b85950df61c1c3f2815d103a07ec3b7857681bb0bdc08d86c700ae1a3c52b820d02e2091c25982f514ca0b8452f82f910a203744548857150620c206ec3c500ae0be417a8a65048e046417b868f05e6046c2a384b30d8e0b0c52b820d10a2084452b875f023a1e3404987f101ba0b140f1833f0cce1b942d34211915221fc10880350666114450783f910ae0b8452f82f505f211642a88a530a3e04cc0878811125a16544598707080920c6496875f0fe2188441880850aee207452986f903f61c32428c45b14a5095612a89bd1236214428547239bae297c7358722884f109c03d41d783ae29523cbc3bd14ba295411c8796834316a40d0898a92d716643ca8844928b26f435f809892670ecc1318a14923b12d425689b08cf3150c29586790e9d0d6e30e89fd06ab18741aa835b1079244e52a81910f310bf6295824705f90e96532852b0749242615387648423015c108418194aa0604159811900920ad23cacccd1315196e52f82e1066e196c031816a8813103455784088dab335c44442df922605a204cc099137a246c4288a4a808b297c4168a2705be01122dcc5b90da91c0e2cd87ed0b760ff438143d983420f6228ec7950a390936359824c90fb36fc48e48719b7e279a2e5cdbf0b951dee6de89e68b871dec2e148598ef636a2364c6c90b8508b6677822c908b33bc4b54843908a331241ac845198d002e422800a822f045c66247ed822e331a2cdc1170015097612e859a8b2f0974661425584aa165a2dac2550b69026604c85968f73210c52a47b79396295237bc7b710e1162e2c58b028897151c225421d802a0872347ca9f14ba082408d86c6862b0c545324025804a294a009c01310f919fe3a9868e8c9724a433f45298de614a211ac3c9046917163dc8a548b5725145324331866229522c4c2e514fd13ae07886f6838b037c0e243938c96299207fc13101fd078617b81e0843f232c2c4401f803e2952008c011043d0dd605a8932819f03bc06741418282295a0f3c8590b55031667c884514ae3334062839303ce20d41ba44e9838e211452b84e909d61fb21fdc845038e331c1fd8a5707fa13ac2e282568fab21140e383fb19f2079c4e68a57147613a23d3c8d10fa91b562dd86d48efb215c31f4703939a079a36aca4903cd0dd61ba89cc8d6702642da44eb81320d8c5fb44e9998e330c3e244bd87de082a218c95504050ff652b8ccd0296261a1fdc00b198e16ea1c4c3110e710dd66638cdb0da909fe52c80c98fe22a6a062cccd14ae002c2de85bb029632e466240a3814629544fb88cb1192191c52b40a38146296458e89f511d9028e13f81ab118a294c25e80c5136e2324465827f09d204d44fb8a6103321c0c06480b50a8e0dd458280a314ae0e2425580c48713100c52740c994c21944064427f818a26dc0cc827f07fa13e4284427f94c212f406289b70e061e9c4628a5313ee232c464819907120edc13f83750c2a1e3c04a809f14ae191c00f4389841e274405a83fb0146100c0628a5313ee232c46481350956295c4bc8a4e818b29644fb88cb1192080c06288c911962c744fb89f511da0e243238a56871327d427588c91196080c2408389137d031652a80c50fb5100e1db878f012602cc3a4438993ea13ac46488cb040612044e487a7118a298425e83b714a606641ef840308b6120c53983890f1e133c55b842700f601240ea877d077d100e1ef8403097a2fdc04c87ed13ea13ac46488cb040612043d38835118a29841db8c6b14a627cc4fb8e170332360c27e8a93138626e425a89dd0dd610c412289cb141e1e3c563854700b205dc067874288630f7c3758d990efe045c6638cc30f8a002c2dd85c10b92396c63f86df1d1a0edc5fb8ded00c2106c2188a57199a242450786b3045a14dc3f486c908e6369c67c8dbd12d6172c6c685cd1b4617542fd89e71bf224045428be5151129ce0f7854693970edc24e8049026204cc53c440393ea13ac46488cb040612044e487a7118a298425e83b714a627dc0cc805712b6017430f86c7152612d41ef8247156e137422882c3056600c401a813310fe203c06084030aea07ec0aa44eb94b2231453089f313ee066454984b514ba0edc295824714ae0cf404b87e314aa1fbc275811d07be119a02ec09300ba034a3f1ca5d0c3e2b423d3c9f7119623241008a5904061f6a359c4230d6622f225eca5913ee232c46482030fb61fc452b40ff823603fa25cc4b909791a8672d85cf0baa1a8433a467f914619fc2b5429980260a622f2c40f14a516b652a8201023a2b92294c7ef010912f654784bc86130e442728308846b07fc294853f04690e3e530853b073a0e3a287c8010a6e143c0be43d99cb6397c73a85e107b217e42f385e50b5a2a2429b87a702d50f6672d8e5f0dea0f2c19683d904951e9e1ef842688df1f8c23788088e77272c53040b194be0b84058465594ca231451887a688cf14ac233458d85ea0aba092c58d024a193222acc911926195422a8a530e761b7c52a478b94e61e2c2fd444b841a112a3c7c09300ba2022257ca55107a))) (q (q (ReplayFast.packedGroup 6 0x3ae472d81151b061c9463f800b17ee1acc6438945106a16ec530805904020edc4ad806b1bb2297c70b8e6b065e31ac525898d0f8a170411d8e8d04b621a467c83e1139a3664364828484b70164100872514c20edc4ad8a5304763a3463f800b17ee1acc6438945106a16ec08a8d830dbe01ac52f8c6b149626343e285c101063ae41d68dd91c2e0a1c3e0811f0df633e44e686c90742295c3e68d8d02a61a846f68a3104b50a1e6ec8e170fae295c666814b19ae222436483a1050e1d642ba42878a7212d452b8e8d09fa3ae452f83ad1bb2016429c88991b32233452386a11bda1ce42a58a3111f61db41464285919a0e843e6887e84b71e9c18881cd0ad908ee3a786d10c29020e02c8083040208ea120c3eb048108ee53083b712b604aa107c3b712b621cc0b688688257163c52e408394a62984035805904021c94031c85714be141c1db895b0fae14ac5758063077e04dc09a88690aea000417187590ede12044d489c9096a020a031c3b714be0b843eb861d0c5a062c0c38093158e156c3c680d306920304031824905660c6c52b8839119e1a5208aca6100b208041db895b00d6297c3ad873d050e09a4170828507361c945298869020a045447a8619039e0cda090c7d714261e9c45688cf1071044629583df09ed01ae496806b15ea19742a2406b925a17dc530872504021f5c02c83b712b6083c4df8291024201ac11d806b125a0164392820f137e0a444168a2714c20edc3eb894b0a8a1cc452b8a4d11f21de412d82130d4a230449e812b02220bda11dca6505ea14ac32b8a57149a193405a8629047519361db80db01a21a0434387e28b1f1b1430f86c685ef1d0c40c406b80b208045308725041e26fc1488a53076e256c3eb806b08b6215c17b8a6108b60edc392820100b2252c25b81d70236295c106858e85ef299417a852b0c5208ea148ca6104020edc4ad86270c4a1f042308a570b161164368861515a9083e530867900b21f5c100872514c2294c72d82f70522295c1db895b125a285c2a2855b041e14ac3fa861d0c9a0efa107c20f016a1e7c3278645026e1bec1df874310fa1872107c3f5142e1fa410083b712b6036c33080d10d1211ec32781cd143e1564387820f064605dc37d89b915a21854240467994ca0bd429583df0475193609b879e8ab7024c07180d2852331fc0058bf70d66321c4a288350b76294c36f8c6b149626343e28d830b82298467c87cd139a170c6c688590e76080453083b70182295c3f9855b01a2036c3e086250c4e294c197895b125a39ac2fb8e170fae285c3ac8583150622443988ded14520a4433c864d082e1f8c42b86628c9b294c53082f507be19e432686d30b1616540dd89c902a90a4675c8a1f0e1e083c0bb86c70c2a3a34148473b94ca0bd429583df04750bde53083b712b617dc3eb82f70906116c24c886902ce19141df8105022a062c1bd816b0cb7024c06980e30cad163e3f88a270e4a080402c88f9129615d45638891026e047c37d83bf0e1e18a455b42f78182189c312873b0b1e287a0a9c85905ed04ae09581528abf157c32d4115830e045243fcd8d148e368c2fd85d28eb72984170875a8ba7297c6ec85d290fb1b5c20e487b876e2982439ca5d0d1e2a5231bc3bf0a560f7c55b41218246048431b406b94ba091c035486b830e062c47f84c28763024c07083b101a5215652e8247078a01aa428c137077d01463f7866100a22952425c3b714c1183e42a860e88c70fe423189c909010c064e483008e6311c40518a028e47291c398887c8e3f39ac3bd87231bf20eb438f48439bf21c7e2e78e0f0baa204c38f4831997225aa290c5270a4229ba3d7c8870f5d0d2615a82e106911fd61ef841c8fd7267c22d8628894f1bec4d542b38fae21aa10dc397073a086c53784a7056519661fe8cb915b118de3eb8658861f2984532830f0c6e267442547c394ca268c19d470994b2295c29487088f5719e452947098a1229544db8709136e19442c647098e9e294a374c09502f11b962f38a89157119d62798e731479183e40f860e8ccf24b4497448b8afe1f0c2d6858087d3294c09a848b07d111fe245847e8c8737b447245cb8a562b322c8ca6506222b8a2bec87b0fe9123e52e82770d8910de53288cf0e71101654882f30b950e0e31087d30fd50d9652f883d04360d9418e433f92662982192ceb906490cce260892110fa3784192ce6b15c21c8a17bca4710fa0bce4738da285a729f43ba4205840a2aec15c42c794be232c52d42b78062241a146c57f05a615f2108c1cd0c7d05b652e8017002a1b1c561416194a6121c0ab4147911a220c43940dd8c3a051c11480a90809031e52c80c701ba015c17a8a650966295c29481d714a5031e06e82f514ca12cc12382e11bae297c75c82f900ae0f141008a570ebe116421985310a4a0c9419986670dae20ac70083f90a3e10dc22187370a521d6437e87090aee294c74681fb0c56031c4e9810f02fe0e0c30e87871011031e67c8cb914ae14a463f88430e6e071c56c89cd0b72294c36f8c6b0ebe08043ac8577132a1bf44aa83f91cb633340ff81fd00ae0adc16180c703fe07f4163848f07f2295c3af82010eb215dc52981fb109e0a3431140c79b0622a442b892d1506080c2c8886d10e620c4246864304622fdc3748be5181a145c1118a891432) (ReplayFast.packedGroup 6 0x17042e48a910ba224b43eb87551d1a33e45448ab911ca09bc1448e1712020f1c0ec89bf02421ac475c8acb10f2028c3f086250761027e52b8a6114a6073c2418a530932043c22d83b7142e0f043aa88910fae0554020809f142e0f043aa889114a61bec37e83eb0e1e07bc201409f8e6e15d4060878f07f604c44348095013e04bc0db81c91589073e0e781bb03c203fc19b43fb876e294c085815d02d62adc11f899f0c890fae52986fb0dfa04dc387810b0fea05aa1c9c4b507250f0617a82f90aa10ec637d866c873f363c6d1878a82e705cc1c9c6eb02d50dce284888686df13f4495436785c20edc26143499b3237b40d388cd074236344f2871e85a73ae416943398d1e074a19bc48315590c9626484c28643294c24c84090c32114214cc09505310bee09b87da85ef33943d18ce28043008c010857c820303f408088748037006400d857c85c7291c27e42bd8c261952159ca650eaa249a14ec98d19f21f32148cd8314861304438428d8c862012143ca5f1bb20eb446b428584020efa11bc7ed046e2bc2095ca5d05fa04aa12fc5a91571096e1d0805d0b9e17543df422789560fbc113423b911e22644d94227826a11fa109cb0914b9083e3c7816a835306a453041e595be1a620d2c0fd08bd061e3a986fb0aa5002e005874b14ad053613b854306dd048e13b82bc820b0ef436380b30209048642b8032823f005c00a873d05390456118822b10a5041e49488a310d9041602180d081db00d44a340dd94ba09dc3cb40db818215d2069c9bf08c226aa05cc7770ab902960e68388810710d4113408181020f42034c527078207d2031c9eb0e4501766c681528017002c3f88a568017018c52989bf14c20edc02c800b124e08041c982f914ca252c50985590a620174392808300d2297c38c8adb0c3a214424040698fae17dc46488cb0406295c1b3896e801702e40348a53026e1f040058a610a86016410083b712b6018c392812b077e295c3f989bf10ae02942f5820313b6000440f88810e52214c08d8aac814b016429d853f031a297c1db8a57030e062c0c4852b12b604ac2a187d70cae048c2ad861d000a08fc28680d30a560bd405a83770c520292069c0db01da1a0407581e502de069420d827107f2288c3318416817301a408f800b14c214fc29d80590402018c3928a53026e0bd41db895b025614ac1df8a5701722b1c1ad40b98df61a7c154860c80d3002c530854300c61f5c02c85750c4e18942308a610b1626fa031c0630fe2295a031ca6100b208041db895b0016385c3928069065e1c9463f8bf70d66321c4a2883514c20edc72d8e17040201640418a5318d61b7c525898d0f8a041452f8dd9075a0b8406987c1023e1bec09b8cf90faa273452b80b91b061b241d087cd1b1a054c2e785d500c63ae408389a5039a3a343d387751bda1ff2069c1051bb21c9463f8bf70d66321c4a2883518d6292c52986df131a1f143eb8a610106002c70b805914ae33341fd814b0172335c6c188890d920e843cf87d714ae052c63f8bf70d66321c4a288350f8a333466b888904020edc289878d01b6376452f84fd10ae0cbc4ad8e5b0eb233e43e68d8d02a6037409a88691d1a0f846cc8da30bf63784031832480d3299475d85430a7614fc095852b07be3a3427e841d00d20f7c295841d076e080449680d30f82294c09b83bf0c3a156c2a240d387be14ac1db895b0a7e14ec17a87d70a26036c3c680d101ce106c355833914a621a431b406994be3764283811514a604dc1df818d0312187431683b101260f44348806901a504561d68cf9065e39ac63f8bf70d66321c4a28835076e396c3eb851301b61e3406883fd018a039c4e6841b0bca091c19c822b1b3237b46c185c9022901a603482fa822b23341d08a471085041e1df818703160e2456384c30c3a114421284c90299037652f82e1076e256c1df8027030e18b430e823f0452097c38988a70642231c1b9864511fa0374449410594a629841db872504021f5c02c85f7142e04143e0811f0df604dc3a183bf14361b5c20e865b0c3904163eb8a570f3e002c39280590fae29841fd808314ae02e46c1814b18fe2fdc3598c87128a20d46358a4b14a61b7c4c687c5199a335c44486c90fd208041db85130f1a036c4968a1710ae0fd4197895b1cb6385c31386250eb2160c67c88ed0e621f343bc8d8d0426216420281050a861384267853b0a7e120407386da820b3ae4410870f05f21a7408281230c621a04450816e820b24b452988570e4a080402c8c0d020a0e8c09a88690a72198c12288950646260c389410594a61b7c6358c7f077e009c0c38ab717ca130c23b8a891bae3a3419940e788a2039c07240b994c2016410083b712b61c9424180b914c2120c02c8201076e256c005872514a6126422d8869021e19141df810706f6139c30e87510f1a0e1456340b994be08ac529849908b621a43228167077e1344082839f081606240c581d70a2a114425883b10171041e322816709a2041c2b2400b80161fc452b406b900215f2005c06b14be10a4530808300161c94035805910ae252c52989bf14c2080414884b703ae046452b8115026e04d42c541159426252c4768a5314c20edc52f82e10402127409084c2801701ac52f842914c2002c041c05904021c941078a528017294c36f84fd0106)) (q (ReplayFast.packedGroup 6 0x17346fc83ad1bae01720e7c77b05e621c2073c4b3078a039c0db412b8d621b1c4544079981a1a14605400780f2001c532812b14c103f6532853b0a02044203ccc6b0efe2fdc04c8cf90e061fb41fe89cd01fa0f1452b874b199a294c36f80071d762994746861f0966091c29582fd0fae20bc4bc85cb0f7631fc525898d0f9a170c03c84b3039e0304530818880f3297c6eb8a6107421b1c03c8be51b0624b44548d8d0d62216472d81b7065e114429b8a891c2e0cca03cc52b0f76015c1e284b3048e0bf430f86c70586029c2e587eb00f20a4a0f0c2f514c1074637989e1137506ee3798334832b02cc3744113999a295c6cc8a5d073e17ec16d8a8880f714241b9807a81fb001c5328ccd14ae052c635877f0b3616f42958d9914ba3aec7468ded19f207846c184fd065217240648bf701fa026472d87ed07be0cbc32c89cd119a2a440898dd706d625946c68da30bf6385c38f411394ba078427e8cf9199a295c0a58c6b0efe166c2de8d83065203245fb8099000e1fb407e8659139a0cbc72d8a530dbe1d2c75d8e8d12f231fc525898d19ae1f3470b834881fb044c1d681e1137e366467c8ccd14ae052c635877f0b3616f46c1832914ba13f42e48857000e294c36f874b1d763a346f689790e8231fc0e38bf714961fb44c683fd0f9a27344f58d8d1522368c2e685fb10e237e47078e17078e1b9c4728a4d091a2ae407e85a902fa2f942cf411383c226fc52e88570fae001c5308a570e96297c5268a27125a20b4246893d0a3a065423e85f50b2a044c53282f514a614ac1db834109ea091411f80950c3a21a40af81d103762a3208fc11f0f8507860038a6114a6116c0ecca6505ea120c4d187648393366452e89eb05c5027e17a82f90c2d01461f18302800f1f5c529809f14ae1d54530800703b21d640e483e10fae1d0402841d994c2001c52b809f03b20b841d982470eaa285c39888910e26267c18682e107c210cc08d8afa83b3376400383ad1bda33e4635877f14ae1f640e387ed07fa27343ea8a530dbe31fc3a08bf7149626343e685c30742173404f8a611c2e1f5c3aa8e8d065e0f8402880c1067e360c02e8df91c1e204c14481890a6214ac24982d2839f18b42bb8575040204dc0c0418987c20b841d988bb048e12cc4cf8719086621a41b0811b008f1b1c023405180ae0b841d984b30aee15242ba82010232046c09b895b14ce1b1c1df84c31552062429785250435001e5308a57000e1d645298a5f12ae255402841c98de61692003cdd719f231ac3bf8a570fb2071c3f683fd139a1f5452986df18fe1d045fb8a4b131a1f342e183a114c2297c50b83c1013e091c3aa8891133e015c1d980610e621c4c51785f71c2e12cc6668e8d065e10cc08c811b0d1e2f9436383370586360c05381e303260fd449688571b1a05ac60586b10cc6216416b8a891cb60ccc75c80a3046a0f7c2b887110a2e001a0dbc3df09b9027e3eb8a5d14ae1d54529809f07f2255c4a58955036e1fc4378888b0bfa266c4ca89a1043e1c143028a5f13e20d0c2bf813b042a1b041dc84cb090a214c0a482a4836f295c52e809f036e0eb4635877f17ee02643f683fd12960cbc72d875912aa255c52986df0fae36643aa8e8d1bda33e43ec87d50f3a25bc41c89cd18fe04dc525898d0f9a170c4f581c902ea08043aa882f0a5627d4575887b0d0622ec04b861d115e0efc12281ef1581072675c81c900a229820e4cdd905c60e846fc85cd1c1e093c3ba87bd1c2e204a0dbc75912aa255c5298a5f14c201464258a170fae1d543ce883902ea11ec46580970f021b5c41581ef0eae02d4028409f94ae027c3f88a9a813f027c52f83ad1bda37646cc8a5d036e13f452b814b199a31ac3bf859b0b7a360c3be81c70fda0ff42e085c90742173463f8a530dbe2fdc525898d19ae22244668a471bf2383c0e48eb91b323a346f68cf90f9a36346d185fb0dce385c1e341c9813e297c49c8a5714ba294c0db8a6105c20edc45d83ad1bda376427e8d991b0631ac3bf877d038e1fb41fe814b199a1b7c63f8bf71496263466b8889119a291c6fc8e0f0b3616f42e085c9074217347468cf90f9a36346d185fb0dce09bc14481c9026e385c2408121100a2724279850717ca0f620e4c09f14be0eb46f68dd91b3229740db84fd14ae052c6668c6b0efe166c2de8d830efa071c3f683fd0b8217241d085cd14a61b7c63f8bf71496263466b8889119a291c6fc8e0f19f21f346c68da30bf61b9c1378289127239ac74681c91cb60cbc3de85db1ce63a141e5832d0496261414585731cbe385c40241c9813e297c1d68ded1bb2366452e81b709fa295c0a58ccd18d61dfc2cd85bd1b061df40e387ed07fa17042e483a10b9a294c36f8c7f17ee292c4c68cd7111223345238df91c1e33e43e68d8d1b4617ec373826f0512298417083b7117639ac746885b1c2e0d84402853709e639cc2f08a4517ca1b942fc41b794a6027c5308755039e297c115848307360b8452981b707a621a20dbca5f0456294c24c83b705c22a1c2b0810b064a136204fca57013e1fc454d409f94ae1d5450b8731145e28a452e8a530dbe31ac5fb8be5013e215c331877d18fe297427e8d991b06295c0a58ccd01320fd4531859719ae167c25d8d8d1b4617ec6f6877f0fda0ff411688cd0ef637e4301859b0b7a) (ReplayFast.packedGroup 6 0x14e10086490f0e036402f805303b5132e52a860314ca25ec1ef85090a5613c4530422397ee2f9425d807904450f9e52f822b0736132c29483e68c0729541998a568c03045c1e045f594ca2bbc3b245f392f60e922f2c92d0be619c432945e383f605722f0c75f0fde1f6a2eec90914c917661978e5b0b360a4423e45d397ee32e46c18d8d1b460a440e7896700d617ec6068c0b03361a0443a401b97ee006a035cd831b1a368c03545d1873614a22dec231011e236c18d45bb851a397a129c3bd0a8e0e32035c06b1485006e07c801a80d717ec03584b8803732e45f28951003604040cd85d90bc503ee07d86b882fb37b46f080c904a503ee07d817c85f30fec46e82f88043215c34f81e70421006e65c89510042006c2be85b38b3a16ca150ca470e46008400d859d116d0a6e14d82a1080d14562e788070baa14522d9c801046516c65fb85af999a03e212cc2590ce9167e4bd85888b37146c31d4447875a111c52f41a19972168c498844703410866548840504321cba1f8c21f129103e665c8be50a16262c07c40f194b20fc407882108b2f1e0c29b8232888f0bdc2ec84468b1f215c0e8456583a221944e044798de627840f384788ab329842ac8a6505ea29544bd87648ac31e54116455d862622aa15eca1105790f966f68df507c903861ee810f0d9a2afc07087868ab737b406483cf083503860fb80e08ab329541998a568aaf22ac18b845681c307e407086908aa317b433542539bea094a2a4c8130bd20dfa28ace5f0a910f961ec8813079a22141bf407980f22b7207cca2101f21452147ce61051d0c560e68314823f2984532811f0ffd0e0e74283e4851f39ac2ef8e6f1d0e0e0c125828f06f915363af8ae3119e2a6432344559972115439a898b108e16a22a4c403082f102c20b436f9b3229741b7454582fa0972294ca5f05da0f4a28ec96b116e164c28cc5370b39145e2ef8a448a2b32e42d48add097114065328a31118a153227bc03504090f961fd83e488fb37b41d6847c85a7297449f82d289e70f8c25986450d8e206a23ec5cd08f9094e536824f04a510966c18ded14ba07d46c684d1080a03241e7842489d70464222843c89b337d4536837f91ba3a141e585cf100e175472f840b1cde0dfa262ca2d0bd2204c26c4485865e396c73584851bda14b40c8c5cf145a131204ec191013a0ad2249c49304a9136645883ea89a31dec27e44cf952213f21e4c3c90d510fae72d83ea88fb175423e44c98fe6155a262c5d5102611fe72d8e6b065e11fa213c499084d130e1008552898312cc3c241858c3a06140b544bf87f20f7c39c44a5875a117e2e78a2d084b093c21244178762105a1f5c3eb0dea0f2c1a4845f0495124e35f8af2891b0d241254485879e37d42ea83d90909093604c86bf049912262e68a470baa1a8c242c5db102625a223fc3fb12d111f6351842488bf0cb419783fa889b366452e85c909f90f361e78df50baa0f34212c5db10260ec446e841784963a1420b441b8baa204c129c5db11ba0ec47428253082f0f2c1be4089897e383404442679c16099a205c4f30bb9100e2798e7487f71ef42ee43eb8f7a39d21eccdfb1c210f3e6fc85d0879b37e470843c78b3616f21e0c59b0b750ec675c85ae87073ae42d9437d9d7216c21b5cebb0b5d0d2675d85b08687023c29a42b9857229720c3c18714b108761c48a64802f005c10e42d785ae295219fc37d14c901a629f8068822304445324301890e0c02009c66714bd003e0078012861b0c34252433587062962199c52914b10cc62448518864b03bc27541c590ca0712031c06303910c3612a859685271fc4310829285f33a1417c43038dfa25ba17cc3cb1cbe0cb42b986d8823f09b408f40838966020a105c4870c2a082a179ce5f1d0a15cc51b425b84ae1b2412d424d849a26f215cc785057211340c942e3915a1bec16dc6fd06210b5e098811b0f3107d66c181f485a71a4c34d42a594ca28c457f41ff8a4e07fc1e640098fe60022149c5a10ce619ba145ca57199a052c36a425b94ba13f46cc88cd152239ac1978e5b1d76363438e81cf0ba614b412d84291bad09be3198631079d086e400853711d5083e6c18a5d1b3213f435b41f59b1a1c720c4c3c903e9037610087f306160372003c0070c42086c3eb83d514ad001e00383dd14c20edc255821b0eaa294c09a84870312089c13586eb04de03043ac899114be285c0878821112218640cc841d041d09be1378a568313295c00384ab07ba294c3758e6b19f22f942da859b18d609543f685bb1b060ca410d8a610dbe0cbc1db8bf70eaa385c6f6852918fe142c4c687c5139a1b2413780c10c4a1d643d58eb90312001c3aa87ab026a0f741db84ab142e208444883c1119210743c78a4e8313297c6ec83ad05c222ec1d0884d0b9a0e741cb8ccd0f9a363402e8df91c1e204c14485db051612ac09a83b705c221ac3cc88bb07ba1bac243824703120cc430085310a5e10840fe8a6f098a2b9a145c71d0dce201437685f90bce2ae45448537025109be10d8a610a52001c243813507ba0edc25587550fae15d42bb835f0dfa1bec100849d04de001c53087aa84df1c3c52f82e106ce22ec2988ae68437298443b8006834b188407d81a4819337b410d400794ae0324003423f929a10ba10dc603039e37e20f1cded0ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x366c3798c6b18fe001403c8023003636344a988cd039e378c2028e170909029e0558451009a046405340ab877a08e423782010ec21f6a026c451009a05aa050c1510819020652b869f0966046422281090f0a134c36d82c9006b295c0b488030d761612011cd9b1b0600146c68da317ee32e45f280bb0046200412e40318996006452980350061019e1d9824709660f7c0f782a709d61dc42e587170e7e103a025ca59066607c43af87f11462182c09b88bd02fd00c652c862114ba298425980570096062c1238a57040a07c430d8031026e197a025ca5d14b229841de816d00ae12cc0338a59009604dc0f88a56809729742598a6100ae0ef4087804b14ad019e123806b018e295c01e833303e21d7c37e813707e21e14298899f01562aca025ca590c4224b419981f10d3e1d7c3f8861b0df60c9c35a88c10c5e207412482b90e1900d62658a5d14c2294c259805702da00d40c5804b0a8e091c56884f70fcd00d62658a5d003229840b6805717ee294c36f8be50b6a32e43008d8319f20ca41978d9b1cb6045c01a8ded00d6035c52b8e8d0666333463f849315b227344a988cd18d6001400d80f90432174c3968de3007a39ac70b83cc809704c4040403d83de0bf40b3403594ba296453083bd02da015c08784b3118a012c01a8869026e1cdc52b823901a21d7c25f8a3108a200f4021834f081a05140ee403594ba12cc52c8a6100ae05b402588c5077a00d403387370de61bf452b869f0ebe12fc5188203039a0d3c31784370492210413c86c713460ab40438451009a0d82033ca5d077a015c259823901a206141dd80950d8d0136050840e806b231401a8a588097231452c8547006b07bc1508a570e721cdc34f8430804732e45f282551982335c6c18a5d06a217ec12e810101f50066011801914c2012a00cca5d003229942658a6114be0f841ef80b6803b21a402340198996008c52f8a6114b2294c00c86f9003a07c452b401d94ba0f84434808b02621be4087804d09660ef42a3873714ae03540688333006a20dc02182050856108c22b8145060d006652e8a5f14a6006400e861d021e0f8402684b301020364310806715a6186c52b406794ba12cc0268019003a294c30e8a5f07c2020406c8621021e295c30d815f0b2a019a0f8c7f10109036652e804d09660ef42a3824715a2081401a80d88103046c040817e80cf297c52e83e1009a12cc12382e100d6084c102816704f60b644368115126a0f4a011ca5f14ba132c0118a6507be29841f080b680ab297c52b87f114ca0bac1f0808d0c42146c25982bb0a7614fc033876112f6268c308862b00aa205c0f981f10b0a0d9438042bb94be299417583e1011a0f7c28d84b3082213bc244833f09f60154099876112f6149c3d6836502fd019e532853f0a76297c175810f011a0f7c28d84ff00ce01fc18e839707a208f624889fe816f29941d2806b1345029e123852b0879008e0118a5914be297453080a70c42295c3af87f107aa205c0f9805f00da2a5c1a240a794a6132c5308a590046188452b875f06661fc431580b680d72974259805504f20822029c22108a5008e01184cb10a9008e0298a650996297402b8bf71bb212cc1978d9b1cb62f942da8cb90c02360c52c8a610046080439b8cf914ae333437983290ebe294c6358c7f05f61b7c03c80050f0a006c4a9806300d60e846f085e907b2035c74680b70b4629b470b85148047297453083bd00a62994265805709660aec3c68a530046029c0b540b794ba0ef402b84b300460d82053c119016d008e52f851b14ba12cc011823d0452231c10284f3014e0bb41b442bb82da297402b84b30a8e294c150c11b016f075c040c33314ad014e265885514b2014c2818e8d14be0f7c2658a5d1bb212cc6c18a530dbe07bc5758cf914c205b41de82eb0a8e0c3c70b8081040202dc3b081ad12f61f6c43482a10b460d8205bca5f00a60f7c1d2408183de05b42a38a5d077a2bac1ef80570a3612cc11c8081085a061415d814510d20414045845681030ef457583df00ae146c11c80d5118e10b405b812f09222a8c04040538996297c52c83df0a362974529810f00a6139c26b84e501060234033831d14c20dc41bb846e80a72974259805715d607bc1ef851b00a60304530883305d606b452b890d066605ea029ca5d0966015c57581ef021e0f7c28d83c514c205b42a38a570ebe0ccc0bd8053047105ee463861d06c2046437c873702f514661ef84b31136091c29584ea8a07297c265813d136e2974530816d05d609dc51c44c594b2186c3af87f10c561f7224bc97b0be910ee52f82e10a3610ec31c816a864f188437e8203064e1542244c1f9092e0e7428142c990ba0b221a8cd9b108a1b8405d431b94be146c046835105c20c6a116c5b51972045c56c89870a320932044c0890946375c1d682668447262c11140418932043c02086190c4604dc22e409994be37641d6848880f332e45fb80991982333466b8a5717ca16d408b8ad9111208b403c825c800b32e45fb80991982335c5f28529116e2114002859d0a6e0972150c6f318fe31ac72d8be50b6a32e43008329022e2fdc04c8ad9139a254c1d08a5d1982333466b8d9b119a0a842e785d514ae142c07c801b12d61cb46f184c48a8b32e42cc85608a5302646608be519ae22dc42282f70a89) (q (ReplayFast.packedGroup 6 0xd3c41f869f0406231425f8009125a29840878857010a1fa403f811912ae1d644f7896f08ba1f7c4ef808f0e6615bc3fc89e2823324b442b86630e6212045068a071392205453884c7061624dc2b584750c7a1f92012c4710b560c5438a8759141a04244e489b9102a22fc451830b0b8e060a010c00d01b220fc52c869f10ae231425f8a3100121d7c4968a53023200946eb8be50b6a32e408b84cb0176296406c800d004231fc2498ad914a6298467c89cd1b061b7c6608c6b0a1625ac02e8d8d0c02170436483a1107e1a7c101808503de215c735875f14620d3c46284bf0a5a24b470b810f1d1a2fdc1978e5b076e0bd42c681ad199a03e44908de1145a204c1bf85e91572015c25981b70d8e091c3a68ad51152085c22e83ff00a5046623885ab062a1c543ac8587141a1f8418583a7117e1c1c40a410990ae0de44d6407f810a1fa4273875f125a215c03f8759039a11742ab89c906f20c0203fc4e7021e215c33187310902283450389c90db629c40e18557087e06740fb83d080a722cc0aa4025801a036441f8a590d3e080c004875f118a215c04287e90212360c5f285b51972180408b84cb0176296406c800d004231fc2498ad90b82294c530875f0d3e33e44e686c90dbe3304635850b12d6363442c8405107e080c04287e90e6e215c7358a31069e231425f80090a5a24b470b8e8d065e396c1728489020201fc666892105222ae46cc8de3145a204c1bf852b0b1a0f240d6802510d2088448589e3139212041bc81cc804b31ac26580bb14b21cdc63f875f14a61b7c0878bf7001a13f46c18cb917ca04643ac81cd08ba05c40e280251346014c4be88010bdd046642b86630e6212045068a07139229c4487819d13fd04262d583150e2a283446c830b117d036652b8dd914be385c2658a530dbe02ec7468bf7065e360c72d8be50b6a32e43008117021229643af80d91bb2385c05d8a610996294c36f8d8317ca16d465c8601022e139c67c8333065231fc0e38c6b0a16330456c854512d61b246c6805d074204044908de11bb2297c746832f1cb60eb407d8a2d157239ac2a441099cd633e4199832918fe071c6358cc115b2142c4e6896b0d92363402e83a1094a03746f0410189961b7c5fb8ccd01f103ee1db8aeb03de0f7c28d810f00ae12cc120854708de05ec3db820105f60a6402340d994ae02ec06c8e6b1bb2297c2658a530dbe3a345fb832f1b06396c5f285b51972180408b83ad18d609546608ad90b8233e419989cd18fe1b2428583a112d6363402e806501bb16bc52140d99bb2297c05d8a610996294c36f8bf71b06396c5f285b5197218041728aeb199a33e419980190652273463f86c909260e846608cd70a3a363402e8c6b01f224846f081ef14be146c6ec8e171d1a0cbc2c683ad035a28b440980d9157217a4735837e80ff12240f7851b021e07fc1f082530a8e1b1c13c868b035a022c26d839700fe08f429040d984822bf205dc0bb10ee298205dcccd01b233e42658a530dbe32e405d8a5714c20ccc06881c7198231fc5f28c6b0a1625ac6c185b5022e2b642a2860106521b246c68859080a078c55e8e6b076e37b45fb832f1cb603e449080c9049e03ec6358c7f090e04d436f810f09560f745fb8d831972037207dca6b11ba0e0c7378e5f1c2e0a3206ecab900ae0f0c4b0815b0b660d8206cc4cb07ba02ec52b800d14c2294c0688e6b1bda121c36f832f09fa360c72d8be50b6a32e430081170246366467c8333065231fc2e4849319822b644e688cd152231ac285896b1b1a078c0fa80c9049e035c55c8a6b11ba0e0c7378e5f1c2e0a3206bc4cb14ae1b7c5fb8ccd01f103461ee8509027a26dc06840bb94b2132c00680bb14a6298441f88c5090e043c1ee8a570ebe1a7c518834f080e08c406b83dd027a0b4406840d78ada0c544cb8a7a81a30bd415781ad041502f61c385430ca21d3a05dc4cb14be294c5308331090e0f74087851b0d9a21bc09a83b7016e10fc52f851b121e07a405e8aed0abe10ec4b083da816f12ac2a0852f031102ae1db86c70966091c18288a910d9029e496885714ee0ac4569870d031e2094433806702dd02862438a5280cf19cc03340818ece1bec2ba40678b420a02032cdd91bc2385c22f404d956a0b4a018c10f0fe2188457486490c5615fc017807d0d86205a015c7e901b9006e5f2850b197209546608cd7044500665fb8be50b6a32e408b8ad9130e08b412682f712ed003600684cb10a900362658a5d096600c4532850907be294c0f7800d048e14ac53083b300d613c40d686c7041200ac033400d899600c45328a5303de2974530816d0a8e003400c8279026600da00cca6513461772006ca59001a297400c82970996015c0188a6507be294c5308a570fe21a7c28484b300ca05c413c813310c2224c12485950102013400d87610fb61bec10182a9059226543654065899600c45328a5314c205b40f789a30bb9006e0878a6507be14242788065083e0282006c4cb0062299452981ef14c205b4006813313461772006c01b099600c452e8a6514a629840f7816d0a8e011c00681ad0bb9008e1188852803700c42658a5d14ca0f7c5298a6103de05b42a384b3077a015c0878509014e29740188a650996294c52c8a61029a3a346668a5700321b7c5f285b5197218046c18cf90652) (ReplayFast.packedGroup 6 0x62c01481490096241425a84b3025a1e8203eca59099600645308a5314be18841ee8135090e0cc4250806d821e297c0e1851b14ae1fc43af861b00fa057404681db00be07cc036807f05c20d941da84f480ff2a5c52b4035868a1092012c10f05ee211c053401d94ae1fbc0f3803480330094006801d14ca142405d83df105e14ac16e896519f2132c6668019139a360c6c6885912f631fc52986df14ae2fdc63580f9124213445f285b51972180419486c9080a06b40f78e8d14c203f470b8a65006e0edc6c18cb9090a378c55c8057096606dc12386c7087e03a416182cf0465009672d8be50b6a32e43008d83003a299428483df001a02ec417852b19f20ca42658ccd0032273436482dd12ca363442c840512f631fc52986df14ae2fdc63580f91242134452f83ad0b9e37646f08a2d049e2bac0d681ef1d1a29841db803701fa385c40983eb1cbe201c2f48ab900ae12cc12386c709d60b0c10d81eb0465008672d8a5f1bb20eb46f08190803b02ec7468bf7065e132c72d8a530dbe008452b8c6b003a375c0128e6b19f20ccc70b807e811f024c3e48808805b043c2068443110e295c3af8451011e04dc39b845d005a055203fcbe518fe142c65c8255198225ac2da811715b215146c18d8d00ba18042e086c9074237b41e680dd1bc101866f08e1707c9009604d801d1bae360c5f285b51972180408b800d14b202ec0128c6b04aa2b642e08cc1004229841db892d0996295c6f68a530dbe043c7468bf7065e396c28483df03de14ac41780370a76018467c8333139a31fc364850b1cd610741d0896b1b1a017442c807f004214ac2658a5303de003452c802514c20edc4968a570ebe02ec4e48101026604dc24081090eb207340ba80fa8203132c0068a590176294c0108025003a385c24889c914c233e436f8cb917ca31ac12a8cc114ae0ccc63f850b12d616d408b8ad9139a360c6c688591bae017430085c10d920e841ef852b0a1200dc41781ef00c2026c29d835b083a39ac4968ded10ae3a345fb832f1cb6040429b804912ce0efc49081fd019237844ea84d882030f7c2288361081e12d425b823113de0b1c51f407f86e62274206843f01d2385c4b38921019237844098df506fe01fc2b489c3137203940608a5706661d7c3f0808f05f61fcc239407f9d1a0cac735859506fe01fc0aa40fb858211ea04dc0250996008452b80bb013639ac00e8dd71b062f942da8cb90c02045c635825515b217046608a530dbe3a341978e5b19f20ccc4e68c7f0d92142c1d0896b00ba385c6c18d8d10b2078c6f6855b0836290c3518ccd034103de28f875f021e245c36b89550eb2107430e81590bc6165420a883881b324b446588c90406120408481cc813700746eb8d8317ca16d465c8601022e02ec635825515b217040108a61076e132c52b8ded14a61b7c7468bf7065e396c28483df03de14ac41782af19f20ccc4b28af1199a31fc6c6805d0d9203e442c84051242078c0648de1049e37d404d80211bda00746eb8d83001a02ec0128509105e0abc4b28d8d14a6132c67c8c6b0dbe295c1998c7f17ee333407c89211bc237d472d8be50b6a32e408b825515b22bc430085c10d92216420281e30192093c02e8e8d065e272473585db1c2e204c46e837f1d0a3804701844711be24942b98a771cbe03dc2cb828c81370dcc4d7809b1c2e204c1fd806102d614dc73588dd06fe3a1422388df143216ec2b94061876e1e3c03082450a8d023e087861d02d601f402482850c9101fe7008e0303f207dc3464037896208d200ecd8317ca16d465c8601022e02ec635825515b2170466080210996295c52986df1d1a2fdc00e8e6b19f20ccc4e68c7f0d92142c666896b01f2363442c84051c2e176200ec021001a296453083ad1b062f942da8cb90c02045c05d8c6b04aa2b642e08cc10996295c3af8ded14a61b7c746832f1cb633e419989cd18fe1b24285810112d6363c4908859080a13440648e6b003a139c07d8ab91bc629ac6fa8e1706fd0076265800d0176294c0108a6114ae0ccc7358cf90dbe32e45f28c6b04aa330463f850b12d604046c785b5022e2b644e688591b06248406484d10c021704364840503de0eb46f68e8d065e396c2c481ad003a2ae46f18a6b1bea385c1bf401d876e1464120854700390096265802114ae37b452986df01760cbc6c18be50b6a32e4300811714be37641d6802518d609546608ad90b8233e419989cd18fe1b2428583a112d6363401b8e5b0b9a0174351824f1d1a37846fa8a6d07f60ec4125837d07963a1473588dc806f16c452140258042297c1d68dd914b2132c52b875f1bda294c36f80bb1d1a0cbc00684fd1b06396c5f285b51972180408b802509ce298467c8333065231fc0e380fb18d639ac285810119822b646cc854512d6363c4908ab90b92083c4668405019237842f485e714d6173c127826707f623741794025804202ec52f84cb14a607bc1d68dd914ae37b4746832f1b06396c5f285b5197218042c4859f199a06b467c8c7f00320ca44e68c6b12ca04043648d8d00ba24841d085cf0d4637841278df514da0fec53083b71cd6237474288df0ae6397c13385e71572146412086c70a8e268c43480368043295c05d800d01b220fc462892d14a6296442b875f0d3e002451884bf04060084012875f1462))) (q (q (ReplayFast.packedGroup 6 0xedc22d8041005a04c409b8869041a151c39b895b011e05ca016c4cb14b2294c00c8a61009600941db8a57021e12641bd8005090600b40cc88c9040620e439b845d0bc60a8c371861d07222b1c2a3805902ee033c3a1402d94a600642658a5914c200d42cd8dd717ca16d465c81170096009452b8c6b04aa2b644968cf9139a16e436f8cc1066631fc28588310b860e8402080510906295c22d84990a120fb40f7844b0a8e0ccc01640519bda0cbc7358e8d17ee396c02885a31002173425c8d8f02a61a8c12785db0762092c1be83cb1d0a237470b8812800b294c08784cb00322964530803509320dec0128a570ebe120c1db8ded0b36375c1978e6b009624b4746845b0dbe2fdc72d8be50b6a32e408b81750c4a17b4465847b02ce21a457c809703de194c67c8333199a31ac0208c7f038e01e400280f90b3a16e42e18d8f074221640a983cf00a2168c40088b501c6081c063880902260e140be4051893203dc213402580322964529804b118a009425f8a56804b132c006801914b2298452980350096295c41f88c510ae1264087875f0d3e28c4101834f080e0a6c14f82830c4607ec0fc81f70f12036c3138759062a26a418484b5075e0092025c59b14bd00d62658a610032294c22d8499021e2964135813507ce24b42cd83dd09561d3c1bd82270a8214f401a83dd026a295c46284990ebe1ce42808a310eb2213c025829f02c1012e1af8470806b0edc52b875f06661bac02586eb076e12640ba86250bda232c23d833715f2194c04b805105ae068c21f844109ea03ac01a404b80a603043ac86190095014e1ee84ab08b60f9c113826b14ae1bac3af83b70e9e14f42a0810f09320dec09a861902d6024c0298955119218bc23889170cca038401a4053821e04d424c8a57121e0f74101883908ba05842f182a3053e0a540c6851114de0d5c299404b82d6024c04788090332245c0704035870a2022014c76911a21552012c50900d21a442044019801a132c72d8be50b6a32e430081171b0613f400c802914ca142452c862114ae333452987f10dbe298401a88771d1a00943108a57127e132434f860b125a215c08787f114ca14240f08a8d0ec2184419a82510c9218ac3ef8203103a1c340b28a51061500960f08a8d19f2125c3b08965065231ac63f81c70c9218ac6c6850b15b22bc4012885913161b2454885a91c2e078c49085d50192204c23f4035801a132c0148a5314c229941ef84fd1b062f942da8cb90c02045c52f8dd919f20ca4635825515b2273436483a1006a3a340258ded074a25946c68859065e396c7358e170131012e0148a650996006452c862114ae294c5308d8314be376465c8be50b6a045c30082e519f20ca4635825515b2273436483a1085214fc29d86df0fe233341ef85f3074a31fc3b089650a161924315805d1316385c6c18a6507be297c1d289651b1a14ac01a8e8d19f22bac087850900421c7452184b300aa10cc0db85a90f6212441ff80ac806b02f45324029801a296400c80291c2e18841978d830996396c5f285b51972180408b8a57199a1fc43af821f14a6043c36f82fb10ae16fc2d3861b18d6009412a89871982170466b88890d92012c6c18be50b6a32e43008ccd022e132c00680190052296452b8a5314c21d7c3f882fb0c42186c01289870b8231ac12a8cc119ae2224364821f0b4e16fc42b86df021e385c1978e5b0a3600d400c8a590c42132c006802914a6186c087892d014222ac0aa82310b2a0cac4cc81f0806b3a341088c7f1cd6142c4c584bb1b1a216401a85bf14ae20fc19389c4806b00c44e48ad3115615742ab810b005e18b418b81db00a608a40b5805f07be00d2029c62d05c2146c087832f1cb6070c3d7805f09ea0d141d583b5084a20f427385048097375c1d0804b1d1a08440188c7f1cd62724569850b0bca00bc0aa818f1316029c2ca80670976247c6c6805d1bda1e0c351881306fe37d46f08a4319f216a2025ca570c42294c530861b0b7e1d7c08780a102aa165406883f1145228bc025899903e1012e42b821f125a041c43682cb114a171c2fe403190ae129c24089b301b205a4365881d10f2214a014cd8317ca16d465c8601022e132c0068a5914be294c03e8c6b04aa2b642e08cc110ae1b7c6ec8e5b0052012c1fc83df0c7e31fc28585450d920e84018404b899600645308a5314b2295c3af87f105f6188430d8a5f021e146c02589c90db6042c017844308760e74036404b801a00645308a5f00520b841d68ded0996294c52c8a570ebe1fc417d86210c36360c5f285b51972180408b807d18d6095456c85c119823a3442b86df021e37641978e5b037639ac63f850b0a8a1b241d08e1719f225ac6c6805d0d4611f4409852b15d60dfc6fa8de10e3a12cc1238acf086a27ec3dc40319d1a1b7c1978d83197239ac70b847d19f225ac02e402994a6006452c86210996003452b861b0ebe1fc452f807d0b7e215c087800900fe00a41fc83df097e198c21b821d0a9623442fe86fb02c61f4c3ef846306161a5c02988aa8053006452c8a570fe21d7c162807f0c1628c40068293123e132c529800905f6188430d8a5f00fa16fc42b851b01e202141ea86fb0fbe0c440b2802913921b6c22180308053182c518893f14c2215c0878a5f0a36045442982150636043436088c70772) (ReplayFast.packedGroup 6 0xd45fb83b70072000c2a1800500ce01cc00185430a7614fc002805300ce294c52b806300f2015c1db82e5137e215c54e84810c3e12d444186f90a56091c3dd82fd10a613041b388af0d8e08c404e82b7101e030c408407980a6294c1db81ef0a56091c56888ae80e729540318a56807329746cc855909fa215c2c78a9d0cc6120436f85c918fe39ac63581c7096a277437c852b0e3222ec52b850b19822b6403d83610a8a25ac29b88cd1b1a07d42678967199a03240f18ab90946378c5358df5051202244f485171c2e17e201ac003000a26fc02980670a86296429d853f14a600d40018543000a019c03c8a5500c6295a01aca5d0ab2163c54e8481096a1be429581ef05ca1c641db88bb0c3a0d84024849d03fa02fc0668a4109ea00d43a480cb007201cc0ac407b99c6339429186cf0f521a5a03cc0030a860014033807900c6295a03cc05305ca14ac38b83b30b96000c29f853b14a60d542598543000a019c03c82470e2e26fc24086f913f6060203cca5300a614ac1d98247115e07bc568406d8dfa217c4d5406787f2252c1d2405394c2143400289bf00062f942da8cb9022e294c6c18ac90a86296467c8e8d00a629746cc855910ae163c36f8c7f1cd6124c6608ad9139a2334033805314ba000c52c80050a86163c42b8ac90a1a26fc0368a5d127e29642df862110ae26fc1fc894b129a253c23084f10c0e14c452b8ab10fe20a4c40189c5099215fc09d8577066a266c10a87df009a1b040b2812d0f4a072c429864b0e8a25740cf406d953a198c24084a714b229744ee850d14ae0144286852b05ba0f7a033cbf700ce00141fc894b0749019e54e86630902129c63589dd0a1625ac2e98a5d09fa36645f285b5197218046c18cf90652172408b8a590ab2124c56c89cd119a2a4401e8cc10a1625ac0fa86fd1c2e001452b8ccd00a2019c07c8dd91572378402c804b10260a244f485df06d6092c1a483cb1d0a0cba033c69f05bd014e286800500a60fe44a5852b09e101662f4892280a7000c2a1800514ae018c52a80050006150c52b806314b22b242868a5303de016402a805304f61b12029c16d0a8e015c1de8a5714621d7c25989bf1356129c37c86fd0622019c40f819700a6214a033c2030ede05d430483430d8e011c24581df0776238a031ca590de611b44bc842f13ad01564df8857153a120444186f910a608c440f82ff040605d436381671552224c49a805480c3080c3ed82010f1a075c07680d480bf1bf437c89bf105a1a7c15488530d96014e124805280b3000c564876480a712cc02b884109820814363890d0325012e1d68a2c807b0eb42e74003800a298452c8a57000600f452e82f50c82297c416892d0382228c45289bf06561d94009ca5f0286004c3af8a110c6a1cc43f08322807b296452b800514a62984001803d05ea13ba01eca5f0ebe252c50887310a6223e417a83b3048e0cf4496882d05fa0ccc52a81ef09661f8c3638052800700f452e84fd1b06295c5f285b51972045c0028a610676252c52c805910ae18fc0e38ad90c02170452985590dbe330463f8c6b0a1616640d38d990a8a23345488a9d13ba26fc57b86f9094e39ac331885b1d1a1d7c0a182eb0a1a333467c883103ea13440288ded1272078c29587c7075a0edc56b83610c3a14dc24e87990402047421588af13f6025c5fb838b1512059455c8853105a209c6ec80030095014637e875f0286252c4df860f12820c443b78203140a1f843048697074e0c2c5388535038224dc31e85bd122a15aa01ec05914b2298419d800512960bac4df8a5300be29540f7803d10ae2bdc54e888310a608c440f82ff040605d43638a38807b001452c8a6100b2294c19d805f14aa07bc42d894b05d614344df816d0a8e0bc401984a7007a1bf40b6854705e222e402b8a5706761d7c4a589bf14620c4403086c702ea022c0bc820303be025c40f85790916049c41d805080c305b451c403d80d600f202fc33314ad01661f787c680ab1654227405391520702028c7a30db9004e52f80a30025012e6f08df507b229b414485e704ce0962020c61501160d7201ac0b302f100b6496894d129e05a44608494804b08fc3b74005800a006452984cb14c2116c0ec400d88b60fb2002c00514b21884265801914a6043c0068aa1098a295a006c005001a29642df801914a600943108499021e295c3af83d5005a25540ab88c9053e245c44f402d843e271a012c59b14bd006e52f822b0ba1001600c800d0996396c5f285b51972180408b8a5914c2294c36f845b006a3a3442b804b1cd60cbc2cd8dd7004a295c3af800507f20f7c1f186450c7e11c41068c6b18fe071c298850b19822b644cf8545048e333412b8d99089a006c67c80630742035c1cf8060800b006453084cb001a29645298035004a120c1db885708b61264087837b005a03043ac8005026204dc434820d0e6e26a40ea808f072500165f285b51972045c52c8005006a003442b802d0c4e08440e38ad90c0233042658a530dbe31ac63f850b0a8a095c70b875901820064530802514ae1d7c1db8ded0b36375c1978e6b00963a3422d8499021e396c30c8cf901ae20c42e18d8f0742054c0208471079a14c46f0871d018e2b3c04140418932043c28483ed08de01ea016ca53021e132c00c8a6109320dec012848314ae)) (q (ReplayFast.packedGroup 6 0x2865328a110ebe252c2eb88ed064a232c04883668137065409a80ff04fa04a41ba8166806b1e6c07a84548047294c53083b705c212a452a8135016e09dc02b83c30662091c454848f003e26fc42b802310a608c404d80a1023628e45548465126a258443682b50b2a00d409f40a194aa04d412384a9122612bc29283408133282c4e785f08083296400182b314c233e45f285b518d609543f68a530006296452b80af14aa1b7c63f850b131a1f144e68d8314ca2b8c4628dd9106201741e083290d920e8452f813511f600fc518875f1c2e12ac2478ccd014229845298041157a000c52c8a57015e295424784ab048e22a402b8098814307d46f080a1157239ac04540a19972294c52a86df18d62f9463f850b131616a407c8ce319ca2fdc3f88293117a1b0c0c587988133299457188cf15321d7c4a589bf10ae080c2a58853136a02144b88b010b5a29a2020ca57000602cc0018a5914a6295c04c8a5d0142297c5298a5514c20b843a780ff0081028641680a701690266059809914aa0282045c059011502ee53281f1153210dc10140b594ca1a7c15e40b386662992057c54d14c902665328a5f125a231404c882d14220b1c4df861710161d9c47788c115161e42056ca65146200fc2b640a7937e29ea050ca6104ee0ef41c680b501660fcc081825301360882040ca650ada020416d408b809600f4409828901160cba04dc2e904e9026652f8a110599008e0578022811b204c35e808c8047297c1a582d500460c7a047c813011b0a24045c9e9082d00d61738352804f0ad437b400394c2294c52c802714ba20bc0458003006a14ac04689b707de1b4a046c7f70ef9022e01a8709004e297442b8e8d17ca16d452a8c7f09261fb41e0803514b2000c0038e170dbe1d5427e8d991b06295c66683fd0b82172403f8a5f1bb20e840198e5b0a0e0cbc045819b123e2fdc10d8593131a0a2c107803d0baa33e43e68c6b03ea2a246f08ab9009601644098e5f0816100c37a83cb065a092c2b989888117000c01a8a5914aa001c0138a5d10ae295c019832f1cb6366427e8d8317ca16d463f84930fda0f041fe85c10b9201fc6ec83a114be33347468e170dbe01345fb808b0a7e14ec67c89cd18d6083c285803d131a17543e681f51bc2012c40983fb01122ae402c8e5f08061bd41e5832d049615cc4c4408b800600d452c8a55000e295c03f858914bd022663f83df0a0e295436f8a890a6e086c04481ed025d022640089588067284c171803280ff193c34f8582809b295c5188a5d10ae0fd43aa81a50fe20a4c026816f00fe0ea4353403594c200d203eca570f261d2c42b87d7137e13b403c897312c6287451188530cc626cc45189dd14e2153c3e887e902721dbc137857a80f3295c27686ad137e1d2c42b87d704e21d8c2f58a3508c205a44ee881f10a625fc45181410fd2260201ac03515921d92039c7d70c4e1bf4067800b089101a64a784a680c7193c030405394be17dc496867b14ae19f433f869f029e20742db4035905e14ac2354027804e000c01a8a590c9e295c029869f0b05014e52b80070666295201aca6114ae009c001803514b21f643eb869f14aa018c060805280c71e7c529820300a6000407f854680a7000c52b8a6100a61f643a08027006a296434f864f0fae2b2429d853f125a17dc52a8a61077a295c3a580630df6080c154881d13f22a32031c4c30e4208e4073405394c20f7c1ac4035800600d43ec8a56806b000c52a800714b100964168a27125a17dc52c87d90fae0094327874b149a294c52a81250556015c47480530df60aa2013ca59000600d4001802714aa1f6452b4035800e29543ec8a56804b001c52a86f3004a295a013c003006a01a40018a5f006a01cc3798a5314ae018c37c86fd0df61d540138a53000629843eb80c10f4e20e400080ff0a8d009e01387c10eb2250425983df0eda161408e846680d31d543eb80db14c2297c11283bd00ae130c3c6872105d60e3c259806901cd009e02b8a61077a295c4a182010472035402b850709662bac1ef802702f501ce3a08a5680c71bf437d83111296284c3da8a56804b1f5c2d286ef0049014e4df87d70aea154c313862501a611844608539123a1ecc39385ac806b298452f82eb0ec9004e40389e90bbe0dac125834907963a14197400394c2295c01a805314ba297c002892d0d62229445189bf105a0cac0018ac914b2018c009876480c7252c3b2406190ae244434f820301a5014e52c8a6114ae000c2a18ac900a600d452f892d000a20b44df8a53005a019c0318a5500bf0bf436281ef0d8d00b61d9892d005a05d43ae852b048e25e419e8a550fc6187c259812a80a7296401a8a5f000a000c5298a6100722b242a1805f000600145308543006a00e40308035000629840028a530072150c03989bf14be20b44968067159207bc029406194aa018c52b405f80be29540318a5680bf07bc02f806314ad017e53089bf105a24b4033816d0a8e12cc03683bd00ae295c34f805f04f6217415f83bb1006018202fca57137e20b4496806714c226ac253805e80e7018c52b4067828e2a72029c9bf14b201b45308a570d3e271c079885d00be10ba01cca5f005a1a7c52b403594c20014029806705ca0eb46f689bf00062f942da8cb90c02045c5298d830a86296467c8e8d0652) (ReplayFast.packedGroup 6 0x33e45f285b51972045c7358c6b04aa2b644e68dd90046083c35186011b060ca436483a10b9a385c409828914a629642ac813514ae1b7c6608a6105c2006443b800309ce00144df839910ae119463f850b199a20c44c581f50d7a27a41478013157216a46718ce505ee211c36781b3035e06c40da838115be1bdc017834c8047298452c8877000a0e6452f800900460012013cab90025006652c80190ab2002453084fd17ca16d465c86011b0633e41948d990b9221dc70b8117000a000c1cc8c7f0926330456c89cd119a2a4452986df18d6142c4188d8d03ea078c0648813051203445308a5708b221dc1cc87610056007c09a86df10ae26fc7358a571c2e37b452f86bd13d23334147898b00261d3c55c84690b52338c17b88470d9e06cc0d781b1036a0ac456f802f004d00ae05788cb0c2d00660048a6110ee2964002839914aa09dc0d484a9048e22a4358802314bd004e6f68286801300244bd8002801329540018019001229740d58a61035a1b1c3624009800a00ac4df8e8d17ca16d465c86011b0633e41948a5518fe124c0018019022e2b6457886c9199a295c5538e1714c2296442b8e6b00720bac0048a5318d6259436f850b1b1a262c42c84050026298442b89bf035a06ac363803f134621a42a388930b2a02aa009c1f509a200f400989bf105a29ec03040139bb23784025881305120eb400985e9157203e42d48bf705ee211c367829303c900fe25982ff048608c404d403990ae26fc52f80390d3e244410189aa8013215c4df894b00120484034866900a100a653086c7005100ae52a8003003229842a1865114a612f4243402984a60bfc110401994ca295c1998c6b14ca295c0028a5915c623146ec8019197215645f285b518fe124c6608cf914a61b7c285883103ea378408b8ad9139a083c52f803f1532297427e8d990c02360c19485c9119a2a4430780991c2e000c3b0894b137e002442b802b0176152c73589d917ee2814042807b14c6269c12f401994ca295c1998a5514ae29945308a59000a2b8c54c88cf00ae00a452a8019091e2982014c94b137e080c2c5401994aa12cc52b8a59000a000c3b08a5300ae2a64532860f129626fc42b82030056152c3ed8899110616b4067885312e21aba001c04114b200640038a55000629941998a568033000c53280190082296404b8a5d00521fdc3be40298006299452c80410eaa1f5c52a8a57011e000c52c80190082295c0468bf714ca0a946ec809714ba0024518814b17ca16d452a8c7f09261fb41e082b30eaa0cbc73588570122396c70b83f51d1a360c2a584370cc600a45048a5318d6298c10186df061a13a444485c10d92083c1d084a51bc207d467c849a812f000c53280970666295a04bc00314b200640208a610016295a048ca650eaa297c50b85f70c9e2bfc462854b0ae207343ac88f30d05002e52a8a650eaa1f5c1de8057011e299452a808d14a628c43aa87d70a9600a421b82030986036c5528539012e12d40eb811d0b021c2c3b5800b019e1dcc05c8388811f1d644ab89550f4e05a410180cf00161f3a046ca6506c60db437d86fd014901060018a6500820ccc52b40418032000c5328005129629644df806d17ca16d465c8601022e3a346c18a5518fe124c6608ad90b82010452e8d9909fa2a7457b88570cd227742e48e6b0df6294c63586df0a1615142cc88cd1522295c03d8591011a37645238a5f1bda385c1d685cd0d46022c35e81f519f222da046c9bf14ca03642eb408b811e0cba042cdd90115010652a8a61003200144df800314ca252c52c8a570ebe015c0468041075a37b46c18be50b6a32e4300811714aa31fc2498ad90b8233e44e686c91982001400c8a5914ae298422c805714a61b7c0018a6518d6142c4188d8d10b210142e681950766385c4df894b1d1a216c45d858b199a1be44c584c10142376402e86a30122021473585b112421af4197808e8123298436286c701fd023652f892d142220b419282c70406162a042c7f10c4226fc532894b1d1a360c54e823b111a19a44ee88971cd601ec2ff85a90f36248404640418006299452c8a5714aa298400c8005129610dc54c8203024206f4362402b9296208a00cc00314b2010400c802b14ca1d544bc8a568057024452e8a5514a629640568003008200640038a57054a297c53286210c4a030409a84870eaa29841fa875910ae10dc2a5820314120214015800b0ace264c08a88aa815b000c5328a5914aa010400c80070eaa1f5c52b808181021e7a032c1cf14be0eb403240a794ca1d6405640918082006452c800314ae0244532875512f102465308a57000629640208019014e297c52980b700ef1894060827714aa02d45328135090e001c51880b300ae12b43aa875908ee10dc04882030e6e01dc11c8ae6816f295453287d7000e1d543cf808194ca28c41af8080816b29940038a310eaa1f5c5128b070e360202059c6210fae29943aa87f10aed029e5328a55000e23141eb882a808329640018a6514ae010452f892d142220b416380a714ba02be4968a6501321d7c4a586b1064a11c41d182030fd20212053c00314ae29941998a55095a298413b804114be24b44168247091e22a40e0409b9152214a020c00314ca296452b875f00821fbc424404194a615640208a61076e0b8445d801f0135)))) (q (q (ReplayFast.packedGroup 6 0x840198428804f26fc42b82b10dfe214c49a8231037e0c62012c023004a150c53040258852298438480238042002452c809114ae008c1998a648047002c52e84fd1b32360c0048a5702962f942da8ccd078e295463f84930fda19642e085c9004229645328e1714a631ac36f850b131a0a2c4668a9119f21f346c681f5039e008c0058a5d09fa36646c1800914ae052c5f285b5199a0f1c52a8c7f09261fb432c85c10b9231ac2858a530dbe263414588cd152233e43e6802114b20094053800b03ea360c6c68d99119a008452c8a65001239ac19782b300fe396c03240258012295c0108a590fae000c3b0808080473a34159807f1cb637646f080268043000c0048a59000e29544ba8a56802b39ac52f8dd9007a012c02c85d510260be2005ca530042000c530800b04f209cc4d1400b8006002c52c80090fae0054010802314ae25d434f874114c200a41de84e311ee2964001800b00121f5c00a80210046295c4ba869f0e8229842a180250052385c0608e8d0a7614fc0628d8317ca16d40a58a5518fe124c11b86c90dbe2fdc6668cf9099a137c2738c6b12ca363442c840500560ef41cb8313081e203446980e503fa08e2015cdd700ba12146f089211512302c40080e68053295426a84df0ec218442ba82010df2080c00084b305de299c2a382390105008e53080210006008c13c82731345008e52c802100121f5c0118a570de6000c3b087ef0e560e52011c02100062984011827304f2268a011c02301820e5401040238012295c13f8a5500ae296453087d700061d842bb82010046041403882ee8047000c004800b14b200540108a570fae1d842bb820100fe298452a80570966075c03783df018e14ac4e8840102210086005801514ca002452c807f14ad00560048a59000e29543eb80030ec21bcc50085528017000c005876112f2295a005ca5314b2002452a8a610006295c13f83bd00ae297c3eb8761001604dc2898aa500860f84434400b8042295400a800314b2008c004800714c2295c13f83bd00ae002c29d853f09aa137c52f82eb0966127c555810514aa015c1df8a950966137404e824711aa0b0c04980a90075008652a8009002a000c52c802314ae09fc02b84c1096633e45f285b518fe124c3f68659139a360c6ec800714c2002c3b087d712ca01746c68c6b0402061c3ce885d0c22189436f83c106521b241d083bd09aa137c2738a5f05d62fdc70b8ccd00e63a340e9861f048e04742c287930a1e2a245218021137e118440f80550572214a013ce6b065e129200ac01500061d844bc8a56802b294c0048a5704fe298452f8027000600541008943045e09e413989a2802b2954259805714c2075c037810504a60054014402794aa29640118009000e29840058a568047294c0048a590fae008c52f80030ec229842a18a250aee08040138a550056015c03785c48057000c5308543077a09dc1c6804f14c2150c0144027801229643eb86f3068d008e530802314ca296437985e114ad008e5298a590012295c52f8077016d00664f485df004e004e1b583cb091900265308009000a000c0098a5d0032294c0118a6500be25ec52a402394ba091c3b0894b1422027c448899f14ae0ccc52a806b0d8a015c03a83388033004c52e8a610006008c0098a5d14be00246668a5714c20ecc17088bb075a37646cd800500323a345f285b5197218046c18cf90652296470b8ded022e216c1998a5314aa31fc362805f0dbe015c24981bd19822b6437c8c6b19ae27343c2850b0d9223342be898b0742291c1a885cd0d461af4735808a804729940d581ad0d8e1b144bd8a548027001400c89bf1d1a2f942da8cb90c02360c67c832914b2385c5308009022e000c3b084fd10ae39ac009892d14a631ac12a8ad9139a1b24011882d125a26fc03383f91296158c53284e3005a295a011cd990ab2233436f8a5715221b3c2c7896518fe33346c681f503c6142c4c580c90b52204c55c8289051a27a42ef802306d6092c1a483cb004f3a141974023925a1ac44df882d14f602644a580d9142200c450186250fc20e8a009ca59000a006473584fd1d1a2f942da8cb90c02360c67c83291c2e29840048ded022e000c52f8dd905c20eb42c78a5518fe008c2498d9915b217244e683a1041e1734351881305120edc45d8013000a002452c801914be163c52a8a57075a37b40118dd919f22f942da8cb9022e31fc2498ad9139a083c35184fd0c02360c1948d990b920e842e68e1710260a246608e6b10ae26fc746894b11e2294c3348c6b13ba1b7c03d850b106207d435e8ccd13d2262c2ef80271489004e6668c6b12ca142c0fa86bd13d2177c522836b0026092c55c8349006a1f2a013c5a9004d008e52f800914c20ecc17088bb10ae00144df800314aa12cc529802314aa000c002800914b2006452f8a5714a61b7c1d68ded1bb22f942da8cb90c02360c67c8329022e31fc2498ad9139a1b241d085cd199a330466b8e6b10ae26fc7468e1714c2252c478806d00d219a463589dd110601ec2858853116e262c118881f1b1a01742d481690d4624840ba86bd011606ac27382ff1501008e53281ab035a24e4363803f0a8e21a402383608033298443b8019091e29541998a568033298452c801910ee000c27380050ec2008c0158a568047002452f83ad1bda) (q (ReplayFast.packedGroup 5 0xb0a001c021001200540228e5b14b2297c2968dd714ae052c5f285b5199a0f1c00580031b0601fc70b801d0cfa0cbc52a8c7f1cd6124c3f68659046e1704364820f0742173c2ea85db00323a340098e8511ba204c5168de103ea259200ec00b0042002400a8a5914be193c0118a5f14ba215c52b869f0872014c15582a9118619fc00e876d11c1008e0108009002a01141978e6b00323a3452f8a590016385c52b807f1cb614b46eb814b17ca16d466683c70006360c52a8c7f09261fb432c82370b821b2410783a10b9e17542ed80131d0a23744098a2d1bc207d44b240198042002400a8a5914be295c03f887714c100560018a570046002400a897514aa00940138a530dbe066c0058a5d09fa366406285c91b062f942da814b18fe124c11b88cd1522385c13f8bf719f2298429d853f099a139c7468ccd1cd600a40018a5700462964004801512ea2954012802714a61b7c005802109ce297427e8d99018a17246c18be50b6a052c63f8493046e233454880731c2e09fc5fb88571d1a333403e806300f228cc5158dd912c6288c1078c6b12ca198c531803d03ea00ac6f08ab90096016440980188053396c10d8593053a36340fa81cf007a17540148c6a80330a2400c402794a6000c4b280271cb6295c0058a5d09fa366400480150006008c4ba80c50b92360c5f285b50296295463f8493046e233454880251c2e09fc5fb8cf914c214ec29f84e71d1a33346c681f5039e00f42ea802918d5009e004800314ae008c52c801512ea29540058a5d09fa366406285c91b062f942da814b18fe124c11b88cd152200840128e1704fe2fdc26684e71d1a0b946668a5300c61b7c7358dd9041e31ac4b2803d03ea378402588130512006402c8ab9005630346058681004d00a623f808910262ae46f1804a802b000c004800b14ba29640108a57004a005442b80290de61f5c23c8625068d00a670b8a751d1a052c5f285b5199a0f1c6c18c6b12ca09543f68659046e096a00aca53085200a472d80230a0e295436f800b14ba13f46c1800914ae052c5f285b5199a0f1c63f84930fda19642e08003046e1b246cc88cd15220094746802114b21d8403f8e171bb20cbc107802d0336247c5fb821b0b260a740fa8de118d600ac55c8014805b008452c800914ae01fc6ec800b000625940fa8de1004200940048a5914ae002c52e8a55009a2f942da8023029631fc249823700fe3764107832f1c2e00a472d84fd1b0633341e387ed0cb217043648d99119a2a445308e8d002a2ae401b8bf7004600a45308a57199a2f942448cf918d60222015ccf9151100a60058a5d0012295c012885714b2) (ReplayFast.packedGroup 4 0x151c0b38409010e106421084510642012437c84c303ad003e52c869f0fae1d2c2c180df01de0c0a005ca6105ea120c4c7400994c2002c0028a59001229940078a5f142223144148a56801f002452c800b000a003c52b854d14c9003e0018a5510aa002c0028a6514b2003c4a5800914ae1d7c54c84370a96080c57b896c801f004c0078a568027002c2ac80030736001452c800914ca295c57188c514a60fa400f843a801f002c0028a5900121534532400b94a6299452c87d70eaa0024007800b0b36000a007ca5f118a2bfc41087590aea29944aa8a590eb21d54004820312061a0a005ca59056600260048a650666295a004c00f14aa2964003800514ca295c3af8325000621542eb88cb040604845f285b514aa31fc24987ed14b2001c65c8ad914ca003c52b80050bae28444a588ed0ebe0c94465820319f2273466084710fb6333466b877919ca22dc0058bf718d6294c36f80f91b1e21642dc85c3080a385c0018a6108b237b473584ab026a0fa400f80a1127600246eb85cd1b3207241cf86a31bc2204c6fa8289100e27a414785f90bce0dbc4008a0f07b9003e530800314aa297c17083b711760e6c0588a530c3a006c241810f066e104c434811b001e06e43ee400b94ca1d7c10f81f1064a080a004c4ab048e099402b83c512be))) (q (q (ReplayFast.packedGroup 3 0x1d92000ca5914c2294c2ac80010006116c0ec40078de607444318012800300340038005001214ac5298a5714be000c051894b14221d7c530873105ea0edc00589b7066629540f7845b000205d431280fa8003003c37d820300b600043fd8167012a1992007c0050241002e52b800914a60ccc52a81ef0012000c005400d800e00145298a5714be00240018a6114b200442ac845b03b1001e52b80070012297c2fb8a570006298417a8a59001e1f643a587d70d3e0032003ca59000e1f6452a40138aca2962008c0a3129628443da400d801a24445138203123227b2006ca5314aa116c0f7800d00220f7c284810f09e2) (ReplayFast.packedGroup 2 0x295a003ca6114aa294c0048001001a000a002ca610012003c0008003000a2974130897b05d60e6c1318aa907ee0e92002c009001e00040028a570006296433b8006801f294c5308a550002000c004800d88b6003426f81950c5100361d2800b802e268a000c0010006215452a8a5700120ccc4bd8a6105ea)) (q (ReplayFast.packedGroup 1 0x9b413482eb0e8e0fdc295850d001613e2002c0050012156427384e10002000c5308a5303de116c00b845b032a059a002c0010006047c00280070fb2) (ReplayFast.packedGroup 0 0x314c2002400280010ffe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040020000000100020000000000000a0008000000460000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040020000000100020000000000000a0008000000460000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040020000000100020000000000000a0008000000460000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 54, 58, 87, 101, 103, 157, 172, 205, 218, 230, 235, 250] 0x4000840040020000000100020000000000000a0008000000460000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)

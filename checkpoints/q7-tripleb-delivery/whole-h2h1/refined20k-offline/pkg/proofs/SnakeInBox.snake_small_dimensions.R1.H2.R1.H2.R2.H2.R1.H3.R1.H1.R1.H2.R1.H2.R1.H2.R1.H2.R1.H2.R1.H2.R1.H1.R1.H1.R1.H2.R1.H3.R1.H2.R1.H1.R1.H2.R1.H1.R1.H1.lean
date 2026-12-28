import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19631461883) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce33c638c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4e01c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de3ac678cb)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1a432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1ca324628c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ea3946a8c5)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6589b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x10616d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239471865)) (.fork (leaf 0x10e18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1131c5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1171a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1de3ac738e3)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c634c61883) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d83b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462855)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459833) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x11218f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae33c63847) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa334648c5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1141dd)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0xee19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce324638c3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161ef)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045f8b9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722dc4b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x18624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c631461883) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10e1f5)) (.fork (leaf 0x16e2d459893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x10d18f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5702e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca35462845) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba36c6a8d3)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1101e9)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1ca334628c3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021e434859) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1340e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c436851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de39c678c7)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c159) (leaf 0x1be35c4f897)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1121ef)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde19c17827)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1b434865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2dc59837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x19a324628c3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ba354668c5)) (.fork (leaf 0x10d1c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 34 1 0 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6704e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c69853)) (.fork (leaf 0x1da1b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x10e1c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d1a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10c153) (leaf 0x14227c1081f)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac728e3)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 33 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3ac668cb)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1b1) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce35c648c7) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b837) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1a631461883) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109151) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1b235c6a8d3)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1942a845)) (.fork (leaf 0x1aa334628c3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5589b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c175) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x72064)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x102159) (leaf 0x1ea3545a895)) (.fork (leaf 0x1151c5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101ef)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc738e3)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca19431825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b875) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11518f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x38c398670c818e30843046) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 99 [100, 97, 103, 115, 67, 35] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x85)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca334648c5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ae33c648c7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f879) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2e45b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c631c61883) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10f1f5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x5a034)) (.fork (leaf 0x1722dc5a899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d45683d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be36c6b8d3)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10b139) (leaf 0x1111e9)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca354628c3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x1021e434839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1341680d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b448831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae324638c3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x118a2f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce31c53867)) (.fork (leaf 0x10f195) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1a432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x110197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e2dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1aa324628c3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x10615f) (leaf 0x1da394668c5)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1a433847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1822e45b899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b454831) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1111a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x87)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b452825) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xba1540e815)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101b1) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ae33c638c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x18e31461883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xaf63ae876116422c8c01d80d285771f1c484405580aa2c9215cc45108a6038a05bc0b70172036a0e4c1c906050ade49d8b30856b24fc59842b38952293459542b19666114c0948428855f0994154c16304190a9e2248b7508850a9659888b10c4e24d2151cb290a1e13f40fd42a18d661ae45a0429f95b608ac594429d9f163e345568b2e853326644cb80de852f358c6bc41c392122edc48341bd964a070c5ba81bc8527099408142919eea04447bb428f84c6040a146c26104d10a261368102850f2d8407e42859d3a3ac2141cf07020a3c2213ecf9704f90a0613280fc84ff1c84594411b82363e8213ec11b1f3d02f659186a1017a1a7a13dc7bb120d09de7a084551e85046e7cd811b1f3909d636e86db01bd09ce4b1890684d307a411b41c383862c9212fc7bf10a9096e4838be9120109560a384bd0389094e59888a312c624fa047c08f0c162ca211ac515166908ce16982cf01b508be2f98b2e845b2ccc211842b00b21144071422b964a051c25e814283c70b5c0f1422981da1b4c3288648844f051c21f4223966a1b4c10dcaab1531086635586b103e9085e07686510d16192210ac7c311fd08361208b89047506f60de8b24841721645ea885c841321a443180e4830715a40f88183046d081629f851083ff25744b28b4083f3150c5738b2883eb243c0fa41f79292250c5a041f5922603920f1c2d501b50786594853f011a07ea0efc53f0a821c720ecc1070212038a0e9cac1155614620e8c88d1122037a0e6c08d15b62ca20a9cb311116054a0e4c33d0686038a0dccfbd1f99053e0a78e108357053c70741a5829e38320d1c14f1c1506860a78e0881e303c4692419f81e2348a0cec0f11a41066e0788d1e833303c468e41318262345a0cbc1311a29064e0988d12832304c4688418f8262343a09ac13519f1062e09a8cf6830f04d467a4185826a33ca0c0c13519e105ce0a28c9a82df051464c416d828a325a0b5c145192905a604c8c78827304e4634415f8272319a09dc13b18b5052e09d8c58825f312c0a5812f187905760a58c3882b72c7c2e1415992962cc20abc2a31665055659888a302a7258c49a415181d617bc44c85ea829f38140008e06829b33ec32f8cfc82931c8c39287270e52039444088831681050e0dc8b24826f267c4d080de80432cac1808021061104d667680ed19dd04c66858d0d025b0524592412599f62dc467e41239a4e34a408fc17d164903c668c80f51a3503860708cc48017002c66a8cc5023e002c099814519aa03c46458c9b195a002c66b8cb5197d047e64f8b6b194103c66628c8116c6320a005c14d01e2051464e8133191e050c63f813918de0494091812d026204d408f800b1f963f245ff400b8016303208fc11f183504d609a8c24826304c4619412d825a310a091c12318a5049609b8c6081e305140998099027204ec6588cb3193e328464d8c8b191a320463d8c6918b603c40978125187630f461b8c2b013630a2078cc4b01e231120a6ccb51985052e0a58c2701d230a20a5c1251855051664880ef192504ce04c814318f902660a2814b026604bc0928c4d189e311c61d8c3d186e30ac04c8c28829704ec62e4145827231aa0a1c143027604dc62f4143827231b209dcc550006315a09ccc6301d6319209bc12302663142091c12d02463102096c131025a30c2098c1350262308a09ac135026e3f247e38bfc826f002c6054135823e3062099c123025e30fa091c12d024630ba096c131025a3082098c13102663f1c7e28bfa8267002c6044131823e305a097c123024a30b2091c12d0246307a096c12d025e3f147e18bf8825f002c603412d823e3052092c123183a04940968fc11f7e2fd2096c00b1805049608f8c108247048c0928fc31f822fda092c00b1809048e609811f963a303a005cb19180100260048bad001504760048bab0015046e0048ba9001504460048ba7001504160048b9f0015001e0048b8d001500160028b51000d03d60028b4f000d03be0028b4d000d000e0028b4b000d00060008b49000503b60008b47000503ae0008b45000503a60008b430005039658f8b1b1679038e58e8b191675037e58d8b1f1671036e58c8b1d166d0336540800a818f29fc00540c58fc2001a061c681000d02fe33e8006817b19ec00340bb8c8e000a056c615000d02ae30980068153179400140a78bba001a052c5d7000d028e2e9800681431744003409f8b9a001a04ec59b0005026e2cb8002813316540014097800e164c0024095800e16440024093800e16340024091800e162c0024089800e162400240858006161c00040838006160c0004081800615fc000407f8aee002203cc557001101de2a9800880eb0f5c004407385960012038c2c9000901be15f800480db0aec002406985120002033c28700010196142800080c70a0c00040618502000202fc27f000101760ae800480b70564002405982ae001202bc1510009013e0a78004808b029c002404381460012020c0a1000900d604e80048063026c002402f81320012015c075000100a60388000804f01b4000402580d20012011c065000900860318004803f0174002401d80b6001200dc059000900660028023000d005e0028021000d0056002801f000d004e002801d000d00460028019000d003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x37021d4cdab1b810e9e6d68dc2874b36046ca400b801635c21d1c00b1add04be1d1812f194d0e8e6518cba82e73e940b9419f9f4605ca0cbcfa51f51062e7d18fa8827304e46ac415f8272355a005c1390016356a09dc15f1a7d04e61d1818b033e065c09d81391a0d0e8e0af8d428743057c6a041739f4e05ca08dcf9902350a767c4829c873f3e1c14e432d9f0a0cb21cecf8306590a467af829087373d7414842ef9eb60bba1cccf5905dd0afe7ab82be85ef3d5415f428b9df20a2a0d5cef703550a0e77a828305ee3c02141c2831e190e5e733831385e239420d1ce210345067670f819c833738740cd42f99c32064a178c1a106260be470b82f11c4d0be617c8e3486273904721414f9bce053a0c8cde5032106166f1818485f7377c0b541a1872a068417d8ddd062637b217dc2fb1bf50e566e383939b660e466ce83099b0e0bf66bb82f59ac206666a6818f824634e20c0ccdf02b9048e17981230332063c67f8cdd0301048e0918d2a85e7331c165cca3196d052e61b814a837330d40a54173837205cc17a8fb282e705cc7dd41b983720b2c17a8fb0859705cc7dc429185223dcc1658f6885230a447be42ef85de3dc41658f6685df0a447bd42bf857e3dbc1658f64857f0a447bc428b85160bdc782428b85063c420d5c1ab05ee3c0a0d5c2831e1d06960d282f71dfd06961418f0a8347068c0d282f11c5d069617c8e3c83473904725419d833a068c1788e2c83470be471d419d9c8239220cdc19b033a0bc4715419d85f238e20cdce411c8d064e0c9819b05e238a20cdc2f91c6d064e7208e44829f053c0c983131be9064e17d8e02832306ac0c883131be5064617d8e00830b06940c283131be1061617d8dfe82d7068c0b583131bdd05ae17d8dfc82bf057c0ce813b1a06064a0afc1231a5d05760ae819b03220614680415d824634b20a5c16b05de0bcc0af814b02ba0bf2090cef11dde0564597402180022cac1848021057e0a2a076c0ed02ee0504090438f949628c21c6c001052a0f9c145400980122c2a1c5cad715b62b741138b2882a3189c366815087132cc449b8bb9127d08e611c8b7d04790e1e59386f917661bda143c28702010e1628c8b348707144459a43818a362cd21bfc71f16510df638d8b2886f71bd459343798de62c9a1bbc71d1651001e003877c86eb1a9c591437380021e2a1b8c0050fcd047608e857281ab0354590436f81de186a1b6c8e1165d0dae4718b2e86d320bc5954367927e2cc21b2c42316650c06076812081d704141f0407b81d601ea067c0cf164103460688b2081a7034c59040d781ae2c82074c301165500b6074802c837f06fc59242ff85fe2caa166c00505990d8e2158b3286c3109c599435f884a2cca1aec429166506ee0dd8b2480d7000c03541a7834e2c8a0d4c1a916450d6607686488403080459441fd83fa2ca213cc00704f1080e1018b2886a324d45984307860e2caa181c30316550d3e3528b22869b1a7c591434b823a2c0a1a4c82b16550d1e0048b0a868b2a5c59a433b8de22c9a19cca9f16690cde54d8b34866b2a6459a43338a262cd20c3c0eb0bd505b60048578807f115c22e8b3e807b00fc01e8b2b0b562c8a09dc1870276338c66d8cd9021e2c8209dc16d164232d465c813b193e02d46504331966224d2197c3ef01b50956012801f04a90bf617e8c48853b0a747c8432d853a3e3a0b6c16d199d0bce1798c7485df0bbc642432b964e17c4190432990522caa190cb270e4e1bd218fce79068a39ea18dcdaf0e5636c218bcec9122a3b2a18ac00501c50c4e6f5826b1bd10c466de8dbf1b5e36c46d18b8b1b350c3e73c886b1cf50c3638b8b28860b051c22342eb96560c245aa830484172ca410181fb088e00d415c420590ba082c3e484448383082417580e482df07045924169922224345a04145911e224c09ac205166904ce599829b08a2109a098c5f301b32c8406c8b5501a904962d3882681e31a2c34880de81c307cc0f880da81bb1a4c34a80de818303a42d04099966224e45f289348017049418680f1026204e4684813502de05a40058099026605146748cd919d6327c65a80dd193e336463880c11641037663c8c8d01c2327c66c80dd1901038664d8c89193232bc65f80e119a105a60b48ca9196a32f20b7ccb502de32fc669800b19d50c360918d32824b351c6a2830d1a6a049469b430d827234140cb819f0317048c698413983160c340b68cd3027205bc660430d99ce05b46668cc519ca336c5b68cd882db04e465a8cbc827704bc6524139825e05a4655412f82da0c34187813902760bf4097430f85e631da186c2ef190d0bf66228055188d0bee6fb80071bf10be671880051c650bde5988efd12d23bea165cb331ec20acc7b1429d853a3e341658f8a853b0a7459a42f59f5a04747d741739f6a00247db416f82d232bc0b982ef0266322a0b4c16f05ea0bcc0b442f585de3222179cc71164e31cc11742f19c461f2471241fb83f62ca2177cc81011e320a176c0e501de038a175c799105d0b9e1658a8b0a350b9637b8b2685c721cc07242e186b20b7e4358b2a85bb0f9422a844285b71bbc59342d986b60d4c07142cb8a4e2cca164c51716690b1e59a8ad7132a2a5a162c6a116450b0e44d8b3085832cac1848021166610ac211807100b2038a15fc06d01c5) (ReplayFast.packedGroup 6 0x139e598897311460cc2272cdaf06da36c20e4cb2b092a0722095c12b0cbe2c8a26ec4cb1e51136e25e843e89b312f422340fb8c52189c06f40f981f22d9407d44d7811e23fa26ac96311fd0a1e56d8aa08093012414344d38d9e2aac55041c996560b440e443738f860dca0dfcb25037e2d640b742bb92c60aea268c26d02851266590875d0ec22c8c01b80d2883703f401880f8825704ac59944039cc63a0c742830f1c9e0e521d1c61f080507ae59a854711460cda068c3a303d62ca2020c0d10082034a1e0c10b021a2cfa0c0c48103010c1e59582ff17320c1a1d0c3d712e60d9a17cc0f501c9048609083c0834b126409081a4857f106c15f42f788360bda141c121050505360a683a085e710dc17c419b886e066a0a5c14d02960bcc6e7419d886e06721d7c437075d057e0a6815e8277053409d4123829605340914139829a04e20c9c14d086e052c0c9416b8296053421b816a85db05340a582ec8343052c0a6843703423a5217ac14b029a0bd2267c14b029a0bcc6e44199829a052c0cc418f829a052c0c74181829a052c0c0412f829a052c09742cb829a052c1658da4874b002c1d2439b88360e6a148c41b05210e7e20d839e85df106c177439988360e621e5c49907950f0e24c83c2835704840d5428b82423bb414544cd89323c62265c4991e35055e0ab8b2e898311fc1598a30897f2cc430f88b106a112ee0ba817901b512e60a38202896b0c446c18d8c86db1d143a080e481ab035c5a980d486d70db45e6836a896739e414e8e7a845f08bc59344b1966a1b6456d8344895f180448144ad82f6098411f44a984c602cc11e44a5829605346a5819882e3091c0b8824086830cfc1a08b3e893f258c4a040c18b6a168c06044978d8e1b3c59481eb04c2090218fc31f1cda393472b449382360e7413e849687471b24593400b829a0e8c24f8d490936124c005449f82be002a24dc1cf1a69126678983f71e2905365998cfb19fa12640a68b26893304ac591441b88362c920a5c14b164110de21b8b2e892f3eac0b94493827604e2248c61f0c06061a11dc0b304ca08ea247c031005e0352245c4bb0919121e26584bd146112160bd817d145d0abe05982ae89072b644ca8aa08903336c0878cd888fb187c31180de842f037c14c8669042d11ee59180df01e219440524479966a2b6c19b4477897a123223ac2b3166510a65928051164a13240a38179028502fe19d80bf06f50316130842880132b4c00440ab91fe031448480ab01c911be30488fe88db09dc7a5446b8f1e0dca234c1db0869119e79a8f4683bb35740ee8d5e88cb35a4231cd4b05e1118659387270be206e21bccb270ec61c8c1c341b9964e0de45dd837a825f32d4097414b837200f40a5445d9aba1abc6af41cf9aba073c6af445b8a8e14fc19b434988862e5422340a78b52029c1a4424b964e2c8c12584330cae030c1a74457922617fc48244558316067a20bc11b065a105a225cd851b1900265358008887b292c51741e789962c920f2c1e503ce036a21dc85917a6216a11dc24702c608ea21ccb270e4a10ca21bce1302ae385220ac44f082910d61248245167d10b6391842c87f72ca439283fa88672c9c125824705ca195c591426784ce131c0b6443184ca03e2216c729168101f67608ed480f701f403d442b84ca10a60bd8236818b1eec48480c510bd108e21181f51209109e1318268884b082407287bb10bd108e5db8601081102961a680a5069d108651f8a491681107e7948f391e9510763e38a6910bd106e7b584cb1ed9105e0c5827d033d10562268b3e855f091c15744138e4e0392208c267167d103e6c68da286932cac2d48a4b06530ca45e683488817113425b8446881307d407287bb1211101e11b8b7b0479029e05382c4880b2c8c32b83870e4a030c594834f023e0a32201c605030d100612282590419095e122825704790ffe5608b2e815b0cec05682e485c70b8c3a0874507fd0b8e39e87450e8e1d041718b4087ff21dc07243fb8cce0dfa1fcca6b068d0fa61f483e701b50fde4d1840116690fbe1818b91060d0fb63ae868f0eb107060e08b2a865f0fb4197425d84ba09bc59f430183de07b406d414182820c021f0c3ff07fa036a1efc1c70396038a1eec261048e058c12143db806605fc01643d98d8e2c9a1ebc94b165d055e0ab87a116550afe7a282be87ab3c8c79941a59e2e3bcc0d243d39d9a3b821e8cea51d710e5e73f8e9482d705ac73443959ca639a217dce531cdd0be617d82f8872736d46e443919b6a373a189cd891b3d0c266c48da4833306646bc41238246355217ecd3b1aa90bd60918d4e85e334ec6a741a183260e5c740419382d60c4c735416b85e205ac0c981a11c350bc61788e5482d70bd40b583951bc10bd617983931b950bce17683911b6d0bb616583091b410b2e16582fd1b150b2e0cc82f51af506660c781991ac9063e091818f1aa1048e0c081231a790a761ad887110f20d4c176415d95f2297a097c12f199205741798ce0830304bc0c082cb19950a46148829c873f0a441cf439b87360e7a1e7cf3f1e9d0f3679e8f4e87973c7479743c39e3a3cb21e0ceeb05150efe7628eda877b3b1c76c43bb9d8a3b621dbce9d1d650ed673a8e8a876739dc74543b19cee3a321d7c1a31cbd053e6ea814e875b375c0a743ab9b5a))) (q (q (ReplayFast.packedGroup 6 0x36a41884555825a15144fa834882831cac1098b28824f049c0a045539ae603446ba44b59652366c6d384b489fb2cd427e83828a0b3b54282454389ba3ce21c9c39305e514a66d7820f1b61063e28b8cc50902063a0c0c1810a2f327c05a8ca08583363c6d182c08a2b133473845058a5e107a27ecba305910d66349835889eb39e416c8e7a89e306146dc8dcc898339e417c8e7a80b7016c07144ad8a2e3c92241c47d0a2910de241834486430c8421b41858aa60612179c55305e506462a98190875b154c1d6414f8aa6053a0c9c553032505ae2a9816a8343154c0d04483978e0ce2197c32f08ff1254246446584c208da062c56901890a1e451828684372cd444b821a8897014c21843299b7a0c4418d844a83832cac10481c10b520ca222bc2b307ee0d92213c36d164d105e57286070a9903162568b670189101e6ae86b71abd0f563dd890f03850dd673c88791cf50b066dd8d8306250a8e5988947056908ee1ba8baf069d04ae0958b2681bb2cc44a380dc8453115c2044201800a0392027cb2904c6080402781fa80af015c224405980b20d8a08fc14709b503765988963127901a6278850f0a0a2cc44538b2f00be018c03280690002047c594815304a602d41eb8947164203741148b250756031411c828d146228b42aa8995047603a416082270192022c0db828884532cc42828b2902a62c8406e8253128e0f5c07d8b2513422cac59484f104da0eac51c855501d200ec59182c101160a8c593812d04510eae0f38a69044d037605a8b2501ba0afe0be828c84eb022c28d423b85ca2cc44b389a1151e2a5409b847d0c0a150c15b88c11209069622881d882a31b4c36a80de823f2cc428784fd0a0a229c597806300d2000408f815102a62cc459386c709062b6c59982771e423cc4597852913420c6c6c18d731d2213d418b8eb51d3e3b7405a827501f6327c6628dc504a6251c5908cb51656393c2408b25054e08ec11c8451089e1134229843903b212cc0d28e6305020f241e38434834b154c6cc812f029a04e46bf8d911b4e36f46e88191099a39c47438e9b1d5a3b0476a852f09ba3ce47a583a50752053c0ce83b5050a0eec09083cd1a6a11942528d7d0626363c1c9850705e637341ca8185072e395c1e88e6d034a3a0c1ea8e991d523af476885171e4a3cd47a382ef057e0a4420b42758c46187c13a8137154105465978aab164d047e598850f0a0a2cbc0008151023e2c8c0a98407016a268407d83aa880f14a4593415182a22c8206ec62701b90eae131840683ff1b1c2414151800201a4031805f1662229c282850f09e213f40a88b2f03fe2c9a172cb310c460eaa0ffc529026e05545988adb0d8e074c59984830a52268405a80fb0136098c1e58427080e0944591855909820d9409582e5069a0de439486fd147e29240ff834703ee0d9a0a8cb31165e181c590855b132a2a345998b2702a2061c2f780b5084e0f2c128811902560d94159847f0ab228c22adc529164d15660f382271649155e2648226823f1a3c08f8b2504c208fc590455585662cca2a9cddb04a2376209cc1391a96354a2a8cb2b092a0a54074454f8f920ab442a42278a7e089a2a6c8ff17c624022a5ca37178628b2011cb2715561b1c0dc401b8036008c0dd44cb9a6e0bf45918d671ad2073c6a482f089532b841a34437817e0392202c1f501ca1ef448443ab9662228c4b38350874f0eac1d38daf1b62369c6cd8b8b1b310f2e0f484a887871874310813685171014593428385160a0a0cdc28b078506160c2819a82bf057c6b54139827235b2141c4cb0795068e1418ecd1dc906760ce8437034639822a4c19d1cb913360ce8e5a85070a0c26641ab9dd206aa2a2cae70a8e2ca2128c54504a22c822a2cb230ece2c9a125c24704950e8e44585ef0745134e44b84d28a53223c29441eb8a7e07aa1edcadb1652151c25c4305892a129c1598b230d1e28ba16bc2d707b5085e29f8304810b021410b4543914a0e8a17cc87105b221e417c436b86d62cba004c96f00110ca61948b2a8a831b2c328868906b10fbe1f78b2a88cb119417ec14d05f903fe04580fe830f1b140c3453d84c62ca229ccad70671128e4b18b308943128c2508b3e8a6f2aac19b453395b60cda298c6cf066914be77381aa84472cd44d08222805b014401644ab8956047223ccb35111e2aac36384788a5b223c56d89048a57223c295434b95760d2a295c1370a532aac363828681af085c06f40cf81ae2d9c06743f187e20fcc06d4119964e046419d41878bde061a10bc08301021b0c10b40b5816a2c82080c0ff16b20402090c1210785149e7278e568a4b0d5c1708b3e8a470c5c597451b81fe2d6c08145199da2145e2668ee305050a866ae82a11abd0a0602982808a2b2cc44b6835085c339e41708e7a86af39ec73c83570a270c3c59543d39cf22e6c73d41a587a60692288c6290c4e0a62286c693133228b2285c10f16410ffe1ff8b26827f114c09f834881ab03545904119978a0b6a08ac415022a046415c45079652366418d85039b4636e20c0cb21196a060220fc3990996107a223c43f00de111a280cb270e4a06e227acf9503f23e4a276c8a1114a037a0c3c8a50c0e061a275c10b021a00fc0ec43319662189419843119b7e0c446cc8da2847f08fc5b3823686632cc445189670661) (ReplayFast.packedGroup 6 0x8ac59a454794620a7e5f88a2e82930a7c43d81488553091c154402d897600b2298c14d164a352c6a985bc8653363425a8da906510bde17b8b308597258c3e38854830b06040a68d530b02363c1658185164d139e2e08b3082970bb40a542f39b360bca0d3c1a71645077672685a882e7259c0b941d59aba357c59281dd03a90b1e59a88a3058d0f66068846507b22ca220dc7c712e2215211ac3e9054d014602882d1165608d42b5429f885a21f40a4423591162cc2115c53f046901462e68b35164e01441fb888f0a6101462e68b35164e014444785b280a30a7c2e68b35164e2ccc2618b2108362c9c14f83ed166617345938b35111e14dc2a2817b09862ca41308147023e08ac156804b00a20794105441b80a60994273888f0a6e15142da80b3083603f408481d90a670ae41e1c2ab08910a7e59080b5164e173459a8b33098614cc5948147111e14dc2a3838b0b6a111c156829f0b9a2cd4593888f078614c214fc05303b20a240468177053d14ce2e68b35164e2aac2e78532804b00940dd45cf8b9a223c59a45cd8b9a2cac599849509860fac0bd856909191736598888b0ad5016602c83648b83222c2b5419f8cae067a1edc26b0b810ce631283ec866b2cd419a833901a20f6a0e6c1cd03f5172e156838a88230f7c0e2425984b21042257c76902d10d3e57284ae81872c9c32b834f01860e1a2e4c6570b41171e75e82ef095b3b44256817e8b872cd4367821a8b672cd43678aab0b650a7e56d829f04da2ca2299cb350db214ca26cc14709b107560ea80e2880b117420384048a6f2cd4367853688cf28fc51c41878c4e061a0bfcf3104ee119a0bbc17f02ed170609681428b7f2ca413685b68b7b118c24d85808b77043407540c18182037a2dbcb290a7e051c0fd44b9965214fc25c45038a0611ca231c2fd08c615b213ac10704e907be20a81ee8b6b04f4229834882ef05dc06d459f9b0636342cf8b268b670cdc5f9833481ff041c07f45b19b7206420c7cb21196a063a2d7ce87076d16b61c9831b164d16ae1878e4e8b53398c18783968a0f363428341738c12241208dc11b02e5169e4828bd3120515ee047810087030ffc555838087231b3c05f414b872215ec0a545a5832206721b5c5f106d506ae76881aa848702cc12145a38a9239c213fcbb704fd1686360833b070d167e1848184833f1b0419d86fa8317062c0cf459d8a0e11ca2cdcbd3095d0cce5d283328487091c0b182428b1f043c15e458d825e0bc22b8ce870add0e562c68ea886eb15fc2b88375072a13941c9456b9662258c15143f99d863b520f7c7c9054d07860f781e0875f2b8c1fc43ad820e042c084858e85af0b5c59841e1965209b40f0435993321b2c1ac419d875a06720a7c14f0339065e1d683ae8237046c0cb418b8236062a1dbc56b076d15d62b58eae8adf15ac756415f82be15ba09cc1390add06466e981908adb35a42b6448389062cc211bc6cf046d12462ba8b3087e72264248412787e6049a01bc0370212072c023806a8a0b3b04282449f928e127a024c1090091133e0b2816101b50bce26782f2884b10947a0459983f600d4101458b9b720e420c2c58b0581052e0a581848b2f2cc44a38967056d10764b1841c88271f1c2094595852e0c2222acb3105ef251c1b341a987320bdc22a41a783522d4c0d344cb899615b22b8ce850ae1164e59a81370a6116461fb83e50a61163e0868b3307ca145c116458d9cae16122c5c57b1b711626599836316de0d7a2c3cb311286257c1b3424384ca090a2bdc31b1b35049e0b08126841f36bc6d884e50426083c18a415b80aa056a2a9ce791cf60dd42a944039a6e2c8c5928d4b039e15ea1e9c57107a6100a2c2ce6d0afd045e08b81148b0737440c845819ace15b2248c5ef092115fe74185708afb2cd455586d5066915ee178829689231b142484425884a3d0a2bcc2971b1d0cb614b831284fb0bdc196827c88e313747c0847089273c9475e851888e737340c244719e723d2c1cc8492884b11c423980e286e307d421280e504122f4c3cc837085af03ec0a940b1809a02c416b43598c9a19941ac412783da049a2bbc657070d07fe55581fe8aeb258c15a4397872a0e5a2b9c79306e5156e04e8298823b09241e2811c8a7b1b0c36280de86d7244c1b54531966a2aac29841419b5e05046d8423781a21b1c29e8236845325c4114436190f20baa0d0c36306c20ffc0d044af922612ba22ac291065a11521a3c975068d15662a3853f067103be07780e482d705ac1cb455390e2039222ac11b04fa11521cec39d04f9145e28f8521167d12962a9851709490e5e2ac83968297145c2a9814a876f15641db42858ab20a12091c517024505ae28b855302d50bb628b855305d9133e28b8553099d066628b8553033104be28b812e852f154c14b42cb8aa6145c16543a58aa60e92005c553001636046cb411b8ab6046a13ec55b04f915c62ac8e988adf154c6bf456d8aa635f22b5c5591d35104e4b885bb10a90e0659a8381170e0cca19dc72508250686095833a8327154c2ac851703260e5c2ae81a08927156c1cf84928acf079c25e8a2c85eb154c28b82f5052e126c0cc4391872206122b1c05d01c50fb63b786c107d90cbe0f1832e8ac32cac25382fe8abb398c1e9455b9f2615147ca45599d1e2cc44538e908623)) (q (ReplayFast.packedGroup 6 0x122e1d285ea8017002c18983a7062a1812239c00b06260e9c25a86048247180c09144639d1215ba21ece890ae90ede74483b6886f3a1c2ba43b18a920ec2213c5491ce5100e26683b0832336ec0c843ed9b7611ca09cc1391b210c4e09c8d92801704e40054309894a0c2217ec4a5062506062528d8e829b060417e414b83020532097c12f05f901be0378b28805b00b40a543dd89622c92168c2d109190dce4cb837283ff225c0ff436f9142122a19cc4bf1661071e04b81c68663127c59842d395ae1272007c2d3001d033e0678b2085eb10dc59a42f18c020dba160c091084d0a5e04784d482bf057c0c0814d0272132c2fe84030bba167c2d2415f9662057c592829702c6053c59a81971c9e189416081e904c20fb4525868f03960f742b48a310a8e10f40f383f700dd0b060af83391651057e65a8181029a04e429882c102be1772160ccb50302053409c85310bfa16940af859e852f32d40c0814d027234d423185fd052e331424084a50bba167c2d242978302053409c8d3508c6364c2fe8b231a960bc414b8b2306722cc214bcb291b3612d42d282c1052e00446dc8da31b0636320afcd4b164a331424082f4829f0cc46e28d4b02be16b40a78d830b06364419481810a610cc659281810a6218346a58331198a120465a82f48c1b352c0af85fd0bba167c2d2460b82660f7a2f5c3a70bd517de2fb8dc50bfa364c0a785831b060ca2302c583029d17ae2f5814e8c0704bc0a645dd9b26363c18843159652366418d85dc802305040088407062917fe14d82ea8bfb002c6c983a68253129c09441978302053409c800b1b0636441d381970a620ca22d6c00b074e360c6c842f385da0bca0eec1dd165515ce7318e6d07a509be04785450b4d00c60898b25165209bc0a3857300620ae211dc23b16450f6e592826b025a0f6a275c0fb06e502ae25580aa89af03f44b984d685e716b417940078ec6001a131c0b304c609d21d5c3ab164906ee59284c9028e17ec136805303750d3601e803b06991316304896711fd12ae275885486df17c4393891306dd0f4e1e9857e851f02cc0ec828e878b0f1412784aa82db0f24262816c8bf72c9402984c909a117e615685568bef04e40c0814c8beb206442c45f385a205ec24645ef84a21d7411e450b99b6142c66c4427812e109a29bcb35111e14da0a1c1bb028517b614d80e2839b151456d81cc8bd70ca42c14465897611922f0c08f04e512be59480670ee212ba1d7c42d0bce0eba25fc96d097d01be5928217044e01bc2f044d58f8e13521d9c2ab08a2045a1d8c3b10766157473845e983020bc2268cb25028e1342283cdc50a0e11ca2f3c7710859179618c83028bc71d441a8448b92c61efc47f437585a2122a17dc2fb06e917766d38dbc8b0b398c187858486eb17741ba40ef880e03ba0e5c0b31641071602581cb038917865948147003a12e42db80350961004e0098b3489cb139459244eb8146217a272c4c90285052e6c1814a862b14a418a84e4898702cc590448b892a122a246c4950986123222fcb29028e082a074c15901d11166275845908be0f021a9c86b06a62caa2efc96310a917762ae857e848339b42bf82411cf516860a085a08bb702d41a845d58a8a2b5c27e45a18636139459480030a52038a167c997059d127659a854515ca0e140f48b288173127459840338c02244c485400f817200cc00742158c122b9410a459b808a03c414f4045932e28da018c031008a07f2077c45d01de07522b9cb25098e051c00d4539945e12fc09b450783d22c9c6c185068963016c09e80e2893f258c24ec88b05ed071e0fa87bb111616ca0ccc199165d06b65328a6b085906660d68b291666071c593847907c62c8412181f103e606642738b2a838f2cc42b48b3511462cc431486270ad22cd40d68b29026e12c20ccc49d03c606620d6c1ad03d22cc45938b350c4e18a459781370b8506b65978b31164e18a431381ad166a04dc2e141ad816a15a41ee8b208253071c09481ac827f14fc1f2813e88ef0054259434594d228b2009cad700262f1c1a242418afe0dd44388e78817b094412380bc82e309040b8825101790cce300891315b6223c2cd852c85932cd419982c8861b04b40a3830c817702ec1c342b384da014c0e241a7964604a40e381a68333059c23b415f82be357409c813b1a6e34d45c18d5e830b2ccc1598a5c8297052c593402d83320612007c00f0059030e0618b2288df1684593437f9116127a1b5c36b165d0b3e446857284ff0b3c2ea407b815e01ea033cb2904fe0dfa009c53916690046009801103a9005600c801503a901860308067087d0b9e15c821683f307e4173438381a207e4548838282df2b94237405b82de007402d411788922ddc2224115808600bc0fe4113822a045c08982b8882729a420945cf932a173a00ec16f003a050a2eccb310c4a25b404c45d794d21444516429f853e28c21edc3db03772de40dd45d5855a0e322e9c3e10ba30aac2ab443d8d1e10f22e7ca690a95015e02b843e8b9b040c07e808f12e62b6c45188fe8787076427583c28a6714cc07145c19666038c14d822c8b7b2c8401c810901a516ce4b181c289af135c081425f92c6097a10ac967042906fe59283df01c604f40df45a9828e09b4103408780aa215203dc08700f515ae02180d88457) (ReplayFast.packedGroup 6 0x12441f78b2b129200e41d78195057214d4222812d027a019c25780e304d609bc19e851b02161282150c68f166214344b18b290d82072c2648b2f1666222c2c88053050210c4084808f032a0ae42a288ff120a1f24426890d088a28c4096830d1492179c257402d96461a3c5988b2f005a175c0a9402d998a180c69a812f062612045978b31196a0604188818f1116258c591868f1cc63d4c18b8f2116663cc413b85911d3e3b740a984e70b0e0dfc24886291656393c0ac894902be0d7c1638eb508de366c2ba84dd0a2a0a141dd8121079a0fac03e852f0a863d2c1cc8291023609d413e82a502fe134c2b38d4b1e4a2b4c56582170a320a842298ebd005a13d41ca435f965e057c59881530c520dfc76e8e9f166609dc7988cc50c0634d40978313090232d40c083111ea60c5c7908b291b32127418d852b09ba0a141af83bd02420f341ae811b04ea0e647a585430a5e3ad403e429793d60a5c2df43eb8ae20fac1af446f965e14ac5978b331662222c2c889630bb61d74007846f07fe02442bc446f83d214fc5998385044a16f415c81c7025611ba1afc1811b46163c2c58d8305f90b1e29f80030572085c15381e70f9212aa0b2cb350d9e0b1a0b0c4c901a21b042df8b2902c22d840a3853f02ca071422f423b8b1208ec1af42a5854a04da183c307165505be3e3816e860f00e412a83068adb0d742b644b59b32368c594831b090233142c58d830969126e2618292824704bc24d81228ab73c942ad456d8ada062a20fc35d0a5e107c0c54471879e11c22b6c39904e9107e20f827488ef01f423b45058a0a0dd2249cea90926156e7908b33077e11b41cc827503160a4413b83ce89bb398c1da85ab08050e9e1d48ebd02420e9c23bc3cd0a5e0e6c2a1811b1e9611da246c42303ea25cc5e9857b120511de1cc837483473b440d1440f9aa615b21e7c4dd079d0efe26e8f3a87533b041df43a79d823b5a1d2c3a507510e7e1d283a687373dfc1cd439d9efe0e7a1bacf7f07390d767c0839a86b73e041cf42759f020e72043c275010d029e0538b2a8253058c094419f8eba067a18fc40f164d013e0278b2886130f8c1ba409181222c9a0e3c35d1665024e0c08308801f024c0e3400d801a003a16fc31f0b1d06060a6818081ff0d6c16f408781fe0e5c4b980868823331469a812f164632d40c7848c814f292c053434b94961d741a5425d828e0d2422784c908160cfc1a1825d08bd025636080948787041c2e043218212011c26b42f394d2152c2ad8854812b02542f88552812b2ccc2cf8095096611bc190845308ed0656264819485cf0f943478a4b071e121c03982e68247048c2c0427185e63aa2104c45909920f0c09e834883db082421d40c387fa17e2056cb2b1c9a1612052c0a5015a030c072416d8a7609c40b6416180a62ca4136816103c32ca40a381e082c3174c59485b1028e14fc264816103da10422d8c3e10bf2036a275c62909da13aa1f4ce631b0602820e6c3e707d207940e6449d9652366418d849c8a17398c66282410a160bf221dc43b10ba1f241d542b3899e0aca2d6c3ff0371070659589470381161672b8584869725441a542f385e60b02100c45d080e08022a3c4370a8e10f22d2c343006d025e28b822a81231d7404880970b91064e7318193061e05aa2c7ce630b46163a1e9c3930583396473683d28253091c01d8128803336c41608dae802f006400b84f48b3f02240488552812b025404b85528b1f15c42d58380840308040ea4579899a0392171c2e3070d1296572860709490dfe5988627093d03ee07d837e833f024404b819e88231664208455d964634d422e855c85f70e4c17d45139b36144a0c8c60300e206440e78b231a6a06042ba456f83220c6c2d841918af20642233c68f08cd06562da8532831306540c481bc8a93360c194448d802206046d141919b36368c2b78190863f168c18f401189e200441f6447787fe04ac1ae440f9b36103c59440a19c9e02821c0ce570a510dee6cd8b291c9e1454246854908ba0fb472b42c587ca0e041bd40a18142090422e832c8143393c5958e6d048215fc23b832c813f028404f82c4895b3af42564373911a0dca289c5790a2514a62138548881f360c20785288aeb366c6d18b290b620644008856f9b060cb2294c3ed002213c2286ca65147e28c21f8ca690a19013e0f4804e872f022c083810286c72ccc1f8836283270bf41c98e4f16560e5c23b819288c707d42f0431f8ae20c7c23145139b460fb211dc12b04750fae29484f4859729a416542d187d60b420b7c97102dd12a67548eab072e3a844a38e4e87b7299c254437d86ee0f6c1be44f589ea144a1dbc5af0a8e0eda2aec58d065915262b884630a8f157473640af811a014c0ec80af051114c600780da867b2cac19e85fe8a0703440f4821b164d01ce0f38b2504da051c0238142807f01cc01f414d829a15b46a585e885630ac42e0414382862c921f6cd8307da2c9a266cb270d820cac2c782f087db13c41f6831b1b360cb2265c15705fd12fe1b6873d0e8e21b45a040ab92c602aa25ac32d09360bf2258cb29060216fa038c313096900fe01f80710b75129645284d4893f2cc44b188a506a10d761ae8b9106bd12766d185b0891b393c595857108c612cc73680150a52395c2bc8502825f04bc2b68d4b0b19)))) (q (q (ReplayFast.packedGroup 6 0x135a019cae511160144042841d05960b5c4b187c70922028c1b9899708d600cc46888d3033e0392022c0af0b6100865978021164600b40cc8152804300b425e8b2f16662cc4445859100a2258c2ed8153054612441bf8629165605642c980b1008a09b40a382170a7e089c22384530f920764010888b06fe054c31485930922258c2c881c3117e23040cf81f5058e12ac53280468043078402687c916561254347875d00020b5414a806305ae15440108651069a286c043404d860205dc06d845f01da10641834045805a2cbc0a98199005a2cbc0288b311cc6258c599888b0b220a8c7278cb506fe054c3148481198a34d40c0818f096a395c7368b2b02be180c0918313062a127426e85a3076e2ca42958edd0eba09dc79883171e42024404a857f0a8e0ef409083cd1d6a01f429785431e960d6c08d827505de05fc79285191d7a3aa474f402d965e1764016804504c6130c016804500ce0132039c07d024214bc024406796662cc4597810711160cc42488b2b02b2129c01d80d5005e040419185e4809b01145978b31164600b40838b3309860a044b9805309360f1c1e4802f011e222c2c880b916562ca436084c30d1e14342c3849101b225241d785e3048a09240338377082a1552022c02d16622cbc44589630bb6011419884911656056401d8247008101267908b331e6209dc238404596622cbc591868f008a175c0a9404596622c8c347850d0eba2cbc44589630bb600b40838b33008a0124045826d028e14fc144804d008e16dc0fe84b101a2084c00083870ca20b5a024cb2f166200b44458b2306622cac0af8e4f02a618a41bf8edd1666164413b8f31198a180c2408cb502460c4c69a818106221d7473181411ea60c5c7908b291b3212742958da309ba14546c18091012a0bf42d7858b1cae39b42bf8547077a04841e6835d023609d41cc8f4b0a8614bc75a807c808f011429f814704da022c445849112920cc459585870b221d744b186c1075e07a410383870086194406c82d7044a1efc0e981c3118206e2022c88b166a11e42e185370446267c594854504ca03ec0a38599022a2cac10f80d8805b2cc4597888b005a2cd42e18223133e0b5a016c02d16622cbc02380730376222c16589630f8e29a41f8841d095601240a9849106fe0b5c31482f3129201140ad80cd0b8a05740c24073965e2cc459486c1008e00b44458b330b2201cc4458b3307e2012459584a70b4a0ae40a9849105ae175c1b9874b02ae234c0d04073808e2b940168b31165e222c59989630f8e0fc420e803300922cac253803b05f2124416b815909960dca024c2cf01f5011e0168b31165e222c599859101f209b40a3853f008e1324061813f0ba214cc05784cf0389011e07c853f165e2ccc598888b0b2200b44b185db066212445958159008e00dc03985bd01fe0d540c4824d049e217c26381ee808f2cbc5988cb5198a011c69b848116660cc45958d83005a03e44b1888b0b22176c2488049165e05645998b3112c6222c2c882c70bb614fc0a3840b0d82003c19d80bf006e042403985bd09320d540c4824d049e0e1c2638517082a042a05fc6c1165e0564599853f028e102c598888b0572034c10b82a707fe148428f84c70f9213341e081c301ca0af405f40499b360bf47278e630c0604bc18981810622063c0e780930ade14540af84dd02b23b74163853f028e102c1368f311ea60c5c15c820f01a6085c153858b07fe148428f81e7098e1f2474f8e57078221541428e6d057a035402a80c7045e040c024839108c5042e09581c6817f230405f40f981f22cac2738b2e81f32ccc0168b2f1662222c2c880f90b4a065406984e109be090a07cccc50c06011c69b812f06260c545998d831b1a12740af8d991b462ca418d8481165e2cc465a82fd0b160ec40c38f31005a3d4c18b8e630b463b7419881531c9e18a472b852b1cda0edc02480c78afe04a427a4049966609dc790843d077a04841e6835d023609d41cc8f4b0a8614bc75a807c808f2cbc5998b3111161644016804709920124061813f0ba2051c1ef80af056501265998b310eba011c029802d165e222c2c8816109921a3c13281cb1652031c016803b16662cc40238b2f11160a84024832307420c641f740c79656251c525834b146202e44b9895d12ca03e407e808f0212042c08681950572151429d837d085a052408880c706d2145c0ab823a81a72ccc25382b0808f2cbc5998b311116164401689630bb604cc13682e7024e051c29f8b2b0816011c599802d166204cc1738b2b12c62cbc4458591058e061c0a984910c520564237404783c212440ac80d300aa011c02682b901b606f410b40d380762ccc253813d0286063426784c701a60a541d641bd854e079c2a74189842e089c15c87c9006e03fc42f41339662258c597888b0d1e14343ae8b330b2200b459486c104ca012459584a70b0e12444a483af02c604f4023838702561a6c0998487037d04f659984a70312182c0de40499662258c05c8b2e805b2cc44b18b23166200b4597888b01320ad4288854b0a22222c4f689f113e624242a088bd09d500b60168b31165e222c5998591027a155c09f85d101c6258c19385db009104f65998b31164600b42648b290d821a3c0e58b2f111616444b1850d05420f241e383a106320c9c19184e70b0e) (q (ReplayFast.packedGroup 6 0xc6c6cc8f531e6212046a58cb50122064c0668eab00fa3af40cd81ab079a150c7a581a902fe3c9476e851880472cbc18b8eb500622aac6628021055e34d409785f71b8a180c18980b304ca360c194858309ba2c8c240802300d2143c25d823d1662094c74f81e1001e251c14286c70666393c1dd84391666154c072840700e9008e5998021016605f45978031111e09941578b2300462ca40f485ef0b7e12e4047802f00b22ca429f83e5152a2a4451681e70756117c3e4832080b30164010826500462ca429f81e9028e16645978031111e0abc59180b30bde12e42df808f005e13041008eb5062e331469a812f0bee371430183131b060ca42c184dd1d3e0a141dd83cb02fa2aac24080611496393c03a4061965207a42df853f07ca223c1328a310496079c1d5845f0f92000c2318b3080b32cac0328a4b151e1212017c3e5122617c43a285a707060b12011c031004202cc59783171d6a2aac66282af1a6a04bc2fb8dc50c060c4c1328d830652160c26e8e63164612043638333005e08f421c85530046292c72785150b5e0eec598800f01ca101c03a4023804202cc1578b2f04ca00c43638333164600bc555823d08720f9479083171d6a3d4c6628d35025e17dc6e286030626360c194858309ba363473184811a961634598800f12c60394203859507da168c06983bb004601ec1638d9900b1008e75a8b2f062e331401082af1a6a04bc2fb8dc50c060c4c05982651b060ca42c184dd006205f45188d4b0b1a363459186c7155600bc11e8439066617bc1248245111e2b6c03281e71662003c07284070b2a0fb473185a301a60eec04f80a50256258c1f28f211ea6120425d829500c20a541f284e30a76071c1b2842f08b210541c681050772094c17480cf129208bc0d6802280c3147402c8d99028e085c0f6843b00c210341b040759cc6331409786030626360c19485830a2a09dc79083171d6a3d4c7988edd024232d40c783cd01260fb472b8e6d0afe10f403e852f0a863d2c0d4817f1e4a146475e8ea91d3d016674f812f0c060c4c6c183290b06398c2c68d8d0666003c07284070b2a0fb42d1831b04ee0c5c75a8f31065a0e4c72c82c10a8e01f40cd83cd1d523af40d585431e9606a40bf8f2503460f4465a8192805f00c456d8b2f06661b1c18d827707ca3c8401080b302fa0c5c75a8f53111e3cc466282af1a6a04bc2fb8dc50c060c4c6c183290b0613747318b230902141c0f484ff0b46366406983bb00ea00840bc80e1043a00c427984ff03e62b6c59786c707ca02cc0be888f15560abc5918b31052a003c143850d01121d8c3b2805708ea28641b1805908a2076409880d90046140419d80ab00061f241168095005e0a4a044c6c7165e2aac143817901c20a5410e84f303e60f940be80b3011211d422b836300b204ac22881d902620462044c021055e2c8c28686c707ca2cbc55580b314620294535812b038e114c22881d90262008c394872303ee094a03acb2b015a292c0668a3100fa29940cd83cd00ca1d8c3b28057196a3b7c17e852f0726150c0ee8f4b1d5612b40d4406596462cac52580a70516128c204405792c605f40598487146229ac0b4852d0b66023c3e48095054e015c0d2829280632ccc6628021055e34d409785f71b8a180c18980b304ca360c194858309ba00c421585071cc6168c0698b2f062e3ad41dd817b04d207cc25e81831e6209dc0578b2b015a0c3c21b807d1e42066c1e68f2104ee0c5c75a8b29063636647988d83004212046628dc5196a0bf41c981dd1d563af40d585431e960d6c08d827505de05fc7928edd0a3100f60108265016605ec1348b29041a094421581f301a20fd425e8183165e0abc59180af1656292c145803d01120bc41958727021e07e41c3848d0ca2074445988b5024900f60e08b3080632ccc1f28b2f00420abc59182650166031c59481e103d20a3415f83cb04ae051c29f8135028a12ec0bc82490b32074c1c2806300ca017c5988227075608d404a82dd12c6131c0d9840d057200c4163841501fa01d403582eb007a292c1b580bd06e1033621b80cd0a8d034e2d783b7019b0c3c29340c780420c6c59783171d6a2ccc13b8f211ea63cc466282af1a6a04bc2fb8dc50c060c4c6c183290b0613742408edd1d3e0a141dd8121079a0d740c5827507323d2c2a1852f00fa163c2788cb5012502fe05983c7021a0a02058c52f0a32019a057c0b1065d02861e6807d083d02560da81b7087d02460978d8d165236642ce831b05fa0f4a033cf210ab5008601085d9165d01467278f2106f60c7c03e8e570a5e0904249404d9d6a01f474f852f1d520f3c75e835d0a32046c7928275077e11b41cc40479cae0edc05083bb0a8e00de090847680671c4438988fe805b393c72b8e630a2a0fa42a34021808e09b40108b31005a2cbc4458b3312c61f1c5348153066212442ed80870a222cac0ac8305006e00b45978b3106622cac058888b0922252401081530a22258c023826d0f8e29a40b2875d00a200cc233841d09560134365865106b215040fa8463025a14fc0fe82bb070e2b7c25f404d82a6144444584910f8e09b40b282d709d6000445e83010bc216da01bcb2302ce00ec0d381c9083a0b6401b85ed0ac1011e5978b31005a00845948033164606640a94017802e154c0ec83fb04d6) (ReplayFast.packedGroup 6 0x4bc30183131b060ca42c1848b07623b7413b831b062e3ad4798800f0662393c65a8e571e420bf421383b705f60eec066812100fa0f3429785431e9606a40bf8f250a323af47548e9e80332ca40f081e90186119200bc3e502da003426480bf00a6099405980e1002e0ab413f8109068600e427d806b054e10fc0ed844f035e10d4106401787ca05b400684c9017e099405980e1055a09fc27d84ef032a0a9c21f8107089e113428d8435006a08340d78279082a128408e4005965e00141988b2a800b0084002856916623b747a98b891cc62cbc6628603055e34d409783131646099405984811b8a3ad418b888b0662054c7278cb5031e065c0c083110b06137428a804f1cc62cbc01080050662393c6e28cc50c060abc69a812f0626120465a81810622160c28a819709ba0c5c75a8b2300b200841578b23165e00142b48b3112c6054c017831b1cc60cc47278dc5198a180c69a812f0626120465a81810622160c28a819709ba0c5c75a8edd1ea6360c04984f101a60eec00b86c70045005e59783171d6a008400285690662393c0cb8dc5198a180c1578d35025e0c4c2408b31111632d40c083110b06137473185150636360c04984f101a60eec76e8b2312c60d9c0be8153005e00c43b18e571cda3c840908b3307ca02cc0ac82210b7a14344a48f53002e006455584f909d203d42808057026211d41e140599652366c20880d31cae0eec02c807d019a360c2854059816615a4598888b12c60d9c0ac82210b7a3b745c4852f0506016453482970a950166594817902fa15a47a98b8904ca07842df84b909760f84045803d090e11d4599804905720a542748362809f08341288d83009e366c18f82fd01a6395c12083bb019a01f4297828316663c8402c8a69052e152a02cc3171d6a3cc413b8543079a3d2c1cc8291023609f40bf8f250a323af47548e9e80a3243c13d404f9a6a360c0498e630c0604bc18981810622160c28a8963062e3ad47a98b23063600bc27880d31cae0eec7368f210242013c36380490a5e01f42c78e9e809f3cc45998277079a3c846c18093063613c4301812f062606041888583062e3ad402f804f0b1e3a7a027c07d0a5e01242a183331e96154c1cc857f0522046c13e817f1e4a146475e8ea91d3d00f60a3853f042e111c2b1403180420abc5918b2f000a15a4598896302a600bc1988e4f032e371466286031a6a04bc1898481196a0604188858309ba3b747a9831b1cc6180c69a812f062632d40c083110b06145418b8eb51b06024c27880d31cae0eec736831b1a6a32d46c1809309e2180c097831303020c442c183171d6a00c43638022806334d46c18b2300be2ccc00c402f8f8e105c17940239e4204840248e9f0a5e163c03e401984ee3cc418d8cb5012613c418b8eb51e4204841e680170666154c2bf80cd00fa14bc2a18f4b07320a4408d827d02fe3c9428c8ebd1d523a7a00bc603025e0c4c0c083110b060124297807d0b1e3a7a002c023004202cc1328b2f055e2c8c002817b0856083413480d104a22ca402f8ae50f8e2cc44458a690155001601187c7165e008415780b304ca2c8c534802f0046008400282af1646173a002cb33004205f40118a69055e2c8c0308021055e2c8c0598265165e008c5348179002e2cc41658055083a00c42f7823d02fa3c8476e8eb5062e331469a812f0bee371430183131b060ca42c184dd1d3e0a141dd81210f8e258c25582c31ea6120400289630f8e0c5c75a8cc5025e180c1898d830652160c731848115ca003c1a7842309aa0cec2028657070e32d40c7870b012602441f68ea90b1e00f2002cb291b36001469a812f1b1a368c30183130652160c731801909e2163c03e852f00ce146475e8ea905820e4c65a82fc800b02ac23180050a8a013c149828f07ee0a7406480cb053628cc5258058800b331401082af1a6a04bc05982651b0636346cd8da300462c8c5348f211d6a2cbc18b85f71b8a180c18983290b06137474f8285077604843e3896309560b2c02a8f531cc6120405584630a8a07ec027829303a606bc0ec8d4b1aba001465a818f05da03941b5805080c30e3c595402f841a09a411f825116520344572805f005e2cc202fc7250aed016623a82fe807b3af41fc80b080631f1c4b184ab058602cc0f480e10a1213bc594806300be0b4c2d9842309ae245407a81d906a611441664017804205f40118a69055e2c8c018802300420abc59781e916522b9418d8eb5062e331469a812f0bee371430183130166360c194858309ba398c28385a301a60eec6cc80d1164629a47908f530f8e120459882cb1116258c02a834f0156101407a8d4b002e15741c98cb51cb215cc0b580cd1d5601f475e819b0356019c76e8518806300c427e82c9007a00840598265047a091401185d5055e2c8c2f78a690f8e2cbc1ff851f16620b2c20e800f094a222c055805501460cec26a82bb01ea195c26b82db011e076408680c90196231c218829b06a60dcc03f80d70942027406e82fe807b14fc5944031871e2caa017c88b0155008e0188023004202cc215850f007a2cca011cb33006200840598023046e09941348b29165e2aac59882af1646083421c82510656003c07284071e4209dc75a8317198a34d409785f71b8a180c1898d830652160c26e8e631b1a16742d180d30776))) (q (q (ReplayFast.packedGroup 6 0x4841e6835d031609d41cc8f4b0a8614bc03e83811d3d005e1728538801f09dc76e81f309760ab40bc83e102c634d40bd8f531b0607a46cc84c91e623714597827f1d3e0c5c28784fb087e05340d785071a9635741d885e9065a0a141c983bb1cb2048429480a0800300045958331165d0026304836f0a7a00c2000c0050002104c01082af16462cc40048b2903d203145348413083618bc2a5849f053100260b7808509d9000601082af16460994059800512e200242b48b891662000459485bf0972023c0458b2f02a6222c317805106ce05640078b29171216fc045853f028e078413282210976005c2de8b3304160ae40de400f841a094459983e5058e003c1b6854b04be120c32880ba80470b9409b400f83ce01ba000c0050012008459880231dba15a47a9855f0aca2e241578d35027602cc7318eb51b8a2cbc18b833102a6393c311862d032e14ac178814d062600bc01082af001215a4598800500462cbc0a9862312e2222c1b382211a6a04ec0a683130c5a0bc429586310662393c00783171dba3d4c5c48eb5000213dc74f8d831e42065c01080b31cc637141948d8d0b06137428a828507760484024852f00fa163c2b8859d0982022c083856b0b5100067908021055e34d409d814d062605640cb8317000a18240598e631d6a37142a4858309ba145474f828507760484024852f00fa163c2b8859f09820cec083807b091e036425d8d83008600046c6853d0b3a077c2d4402f8802360c1948d8d1e42160c26e8515005e13dc74f828507760484024852f00fa163c2b8859d0982149404582110b5100be59983e51e420c5c75a8e9f050a0eec09080490a5e01f42c785710b3a0d5c170809680472cc430f849e802f0f94599400980420abc5918265016600144b88b2f0012001401082af01660994597802f047e2cc400381f316660f9400b8f5304ee3c8469a813b1b0604e41348315073e37142c1819d09ba0c5c7988e631d6a008a004cb2903c207a414683cb04ae051c29f84bb0bde16fc25c82490b3200041fe808f01ce03cc07b814504ce0144598800900d2018c1c282a7044e01dc02e84b7036610d41dc803f01c600e40194009828a25c409a815504a60b9424186310c5e25240a8865100120b8c21d403386aa01aa011ce9f050a0eec011403187461824591836f01e200c2017c0050c122cbc18b8021055e34d409d80b304ca360c09c8f3116463ad46e2817b02fa3d4c598888b16663c841f28277005e17bc01986c30d8e3a7c76e814d0bee0ca46c6858309ba0a141dd8121079a0d740c5827507323d2c2a1852f00fa163c2ce870d06de120a019c00f062e34d409d8d8302722c8c4b88e631d6a371402f80310a8a2b6c0e98e9f08c23b742a980e50b7205342fb83291b1a0ed42c18285077604841e6835d031609d41cc8f4b0a8614bc03e858f0ae2167428a81ed1c9d00c6591805f07e6222c304836f02e608a4488890d00620204328847b06f20e1c5248421035a1dd41a3403188fa0302017c3170276360c09c839f1cc63ad46e281e9062a160c0ce84dd1d3e0a141dd802387e60c5c75a8edd02420f340a6850705be01f429785431e960e64148818b04ea0066172852a802f12f40f1847e800f05d40f8823e800b008415780190ad2005c5988005165e222c5c48b31164629a414b854a800b00841578b23005e28fc0028023002e2cbc029826501662b94598888b12c61f1c15d84d506ce135c01989110e0a043c1ed81f70432001a017c02100322cc400b82af164615a4017402380420abc59180231496393c0108dc5198a180c1578d35025e002c18983150b06100c7908b331b3200645988017165e07fc572831b11163b742b48f53062e3ad4002805304ca02cc240800f0f8e32d419084d71d3e060408382850b3a10941dd8e570702048402682fb1b060bf2011c021055e00645988017164615a40174019965e0064595833080332cbc0108005166202cc1328017055e2c8c0188021055e2c8c0118a4b166611d4002817b165e005c534801913d6152a018c26916522b9459982d10662006423a802f894a29a42cd402382f605f400b829e80330034598888b00a6099405989630f8e13541b384d7011e0564225832306320c0c17580c9052a038411c4017802e2cac5978330802f0084002800d099202fc02982650166005c5c485650abe00c45998021002e15a47a9855f0aca2cbc0028b311b8a33141578d35025e360c6c684c9017e0994059848107ca008c00b8d830042371466282af1a6a04bc30183130652160c2458d8d000a00340ba80190b3a0ec46cc82211e420f9418d8edd0ad23d4c2af8565165e2cc444583171d6a09940598481001e258c19883671c9e32d40ac8e5705fa16f421383b705f60eec066812100fa14bc02484f9032a0824247851a8047100420a82171b321674011802e80632ca40f084b9028e098c061853f07c200f425d820906920d0c01c806b041a01e4234402f825e180c18983290b06122c1d88f2106363b7418b8eb5001e0cc47278cb51cae0bf421383b705f60eec06680728047014c27c8209054e1f242e6401987ca13241d9813f0089005e59980210166001400c816d165e2cc46e28cc5055e34d40978d831b1a132405f826509020f9400b85f3047a3d4c1248245082a085c6cc859d1a6a) (ReplayFast.packedGroup 6 0x34d40a6813b06260ca42c185a31d6a2c8c7a983a7000a352c138401980022cc459a88a30afa2cba004cd350276000459a8b31114632d40a68313004237140598003002e09846c1848b0652160c26e8013028e258c1a882531cc609dc7988edd1d6a2c8c004899f026e008c79080f101360274662818f0016120400885a301a600647278e57165e2aac23c83171b3600541dd82fd0a163d4c09080cd097a287451083cd00fa177c29787c90f76150c08f81171e96116c2288453073a03442d0811b02e20e4c1ba84b30952171a00ccd35166a2cc44518cb5029a04ec18983290b06398c2d1848b09ba034c790896304a609dc76e8b2314960c3c22a88190bea121c750885d040a28842b887bb08a23d4c6a580ef04e20e9a004c0011662004c0a3802104c22cd412983d7114602cc17a854515b600645978aab0436140c19a83d90b32002425e848908be00e412a83ee8033000459a8b311146258c22a8b2e802f00045948479165d00566cd8e4f1b060c7c02340059d6a005422e84b30a460012007ceb5001d002e6628481012500262a581e7088e016a003c8a305e900162b8800880072ccc0008b2f08f20c5c59a888f1d6a001c69a8b310446002c002899f1e423b745948001002613241d982771e622cd40a78e4f004205ec7a98b7d1b8a02cc2418cb51d3e33140c78003029a12040c8851308060e041428008800b000423c8b29099205e459a8aab111e00140a38b7d05ea15641c581fb055a023425d400b80022cc400982771e622cbc59a888f044611e46cd8b29062e3ad4003814f1c9e00840bd8f531a6a2c8c6e28e63002e002c4cf8f211dba120c662818f196a120409781910822137428a80d3077604841e6839b02360dd41cc8f4b0a8614bc016807c80172ca40a38001166a2aac5be817d02f6140c2ac8a2f0ace07ec23a845f16fa006c595803900160a5425d8027019d005e1eb825280272cd445189950025003e2c783a902420f341cd811b0a461412005cb2b00720bfc00f802480130eec01b400786622cba002cb3501a207942e58336800735740ea81b1072d00060108001055e2c8a000c021000e07a406280010012000c4cb89ed0a95000e0028b2f1662222c00180830905000e0028021000e2cc44b38b2f111607a4062800300020a6407883448013001400381e904c2002404786090b6d00265988b2f1116000426a400780420abc5948b2f000200145918b31010a259c445800707e6000c06f400791420852000c0011665000e31183508003000c2af8565171200145988967000213241f28007165209840a3853f044e085c2db820b011e2cbc02581130f922ca444580b9120e2cac48a825d007201ac0eb8415077203ac18e83ee800f00841578b31000a2cbc4b38007016a0262003cb2f1662222c002896707ca00042648009044e1f240e189150042000c2af8565042e044c227814704c2001c05c8b2b080210541a083b901d60c9427240098042000c2b480051662259c59780b91b8a0fcc74f83171d6a393c0cb814b1a6a053418983150b06100c14283bb00323b747a98d831b1a16741c0807d0a5e0a0c0244007964600140018b2f16620fcc00c800112ce02e4595800d0c120f942af8565171213240ba82210462001c11382170b621f24089854d02620364383870d005216b41154007804200145988b2f000615a44b380b91d3e052c69a814d06260fcc00c8e4f032e0c5c75a8dc5062a160c20182850776001c2ce8d831b19001e72783171dba3d4c75a838100fa14bc141804880072ccc00780210002002459480c304c2001c05b82390b6e08fc25d802b011e12e429f8147165e0014598896709920f9410584fd044e074c00187c90a9a096c548890f03ea0db421940098042003c0048265047d0026599816316462cbc59880051116003c4b3800109920f94004853f044e074c3e484c503861c1c38681b911820e22004cb2f062e3ad40028b31004205ec74f8dc502c634d409d800915b6360c09c83150b0605340058d8d0b3a0ec414283bb1dba09dc7a98f31002e393c1c0807d0a5e0a0c1e6835d031609d41cc8f4b0a863c8200bc967002d00260028b31001e2cbc74f82771e6202cc18b8eb50042058c5be817b005e393c0cb8dc51a6a04ec0a68313062a160c201828507763b745918f530bde360c6c6859d070201f42978283079a3c842a180091e960b942b6402f92ce005e44582f6801f2cc40078b2f000a2cac4b380b8801f00840f8800103e60014598896709920034298823307c20ab4597888b166609fc14a84fb09de1124226844f001e00ec25383c5002e096415480b50b2e03a415b400f804207a46c181f1000207cc0078b2f000a14c4599827f029604e418a8b29063636641d28dc50b060674264800d07c20ab427d844908a23b7428783091ea609dc7908b3111160c5c74f89671e623ad45918d35029a141c1d88285077604841ea83cd01de0d740c5827507323d2c2a1852f00fa14a472c8393065a352c2f44017867e0ee4185400f804200147988b3102fa058c0bd8f21166609dc75a800103d22ca418d8dc51b0634d409d8139062a160c6cc83a5033a003c4b38b2b1646292c00b81e91b0634d409d8139062a2ca418d8d99074a37142c1819d1c9a100c76e8f531d6a2cbc18b814d0a0e395c21383b70776)) (q (ReplayFast.packedGroup 4 0x2cd4001824702c62cc4059849704360fdc555800503d6051c129833107ae2cac2de803b0252010407182b90536110c0368560800b00045948479165d000e001800100262cc2001cb3300062e841f3800909920fdc59180011662002c1308147000e00142a284410556003c00480030016051c00083f71662001459a8261001a0732007cb2b14961214214801d03ca16641ee820280172cc400183f70002001c5944009800634d45918001004237145978b33166a0fdc598821b0d8e3cc409d83e304ee3d4c6a585e9081e3c8403884730b06137476e8e9f063e0a14007400380062cca003cb3515b600160038b348007000c00285fb00022ca423c8b2e800b00045988b351146258c00d8d350276000459a8b31114632d40a6831300423714059801704c2360c24583290b061374009814712c60d4412983d71cc609dc7988edd1d6a2c8c00483390daa02a40c7800b00223c842d18019000a2cbc5558479062e116c00a8f53143a288451484db09b21f2404384ab04e60ae40fa824b0b79006e5958455165d00165918003002e002400c80211b8a34d40008b351662228c65a814d02760c4c6c183290b06398c19c800b031e00442d1848b09ba034c7908481198a258c009825304ee3cc476e84551d42163c00284bd144217d402a84d0800b) (ReplayFast.packedGroup 0 0x164e2c845928b3300022cc40098b2f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000808400000040001000000000000080045000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000808400000040001000000000000080045000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000808400000040001000000000000080045000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 84, 86, 90, 103, 156, 174, 202, 207, 215, 228, 235, 250] 0x400081000808400000040001000000000000080045000000810000080000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)

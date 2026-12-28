import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5702e)) (.fork (leaf 0x17e2c45788f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a631461883)) (.fork (leaf 0xce18c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc53897) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac1782b)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c66891)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39471865)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x6704e)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718c3)) (.fork (leaf 0x11018f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1bf)) (.fork (leaf 0xee1a433847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c4684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d86d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xf61dc3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5b036)) (.fork (leaf 0x17e2c45782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x131832))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1021c434831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45288d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b826))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c153) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4b837) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1151c5)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x6d05a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43a869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c718c3)) (.fork (leaf 0x11518f) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba15426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1161f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1be36c678cb)) (.fork (leaf 0x1722d44c839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea1b434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x5a034)) (.fork (leaf 0x1de2fc588af) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459833) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6a054)) (.fork (leaf 0x1de2c45782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1141bf)) (.fork (leaf 0xee1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121ef)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61d439853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1101c7)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39471865)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c45788f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1101a1) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2944682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0xf61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc59897) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227448821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1161ef)) (.fork (leaf 0x1662ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x16a2cc51833) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49437f42e58eea1a0216ec7410e8a2caa16bcf5d08e63d7a169cfb702f63ee2163c6d114710b1631686588583081c13542bf8d8e28f20eac1d51621047e08f812702d50af658786ff177e1bf211acdb3046a36d213ec27d16350aee58c82b717060d8215cc8a114690ade1b28b18856b05ec2b2409f813e185458a4275853609d2158cb0f10221b4415642af8a562c7a156cb0f0b76293c37f42ab860e0c0c0b242a9884a10b4038846f02d1094e18582528273254409c8956854f053422e429d8eae1d7413c429982e21a1c366868084df09d45ba826e852325645ed8956851f073c588428d88020a1e2a98526850b26c44db8b2a84ff15545708b1484f3258413c427d82aa24dc13cc96502d5094e184816484a32c542a9824f813a088a126c105020e05a2125cabf0a5d0916480890502cd08b658a822d16c208a20aacb1b1266055449b4243870e0e140b2424187b22c7411dc8ff131508ce1b4836f02d108967ec8fe8836306c470b421f8362385210dc1b11c2508660d88e10842f06c47074187830e349a10ac1871a49084e0c38d22840b061c6904203830e347a0a8c1511a3108060a88d1683ff054468a41fd82a2344a0fdc1511a2106460c88cfa83f3064467c41f7832233da0fac19119e907ce0c88cf283cb002c67541e1834a32720efc1a5193507760d28c9883b7069464b41d9832e31ea0cec19d18d5074e0ce8c68833f067c62e41a7833e316a0c9cc4d034e064c61f41c9834e30ea0e3cb0710d1071658585d483872c2c2e941bf961617420decb0b0b9d06ee58385c083731a8439d41b78e7e1a3438241b582de180c48685f8836703ec58641b19c16000470641af99fa1a5467f41ad83962c420d5ca6b1622017c58c41a1961e1c1c38288cd0b7a0c9a015c32900560cc20cdcb0f0e0a2e7c381419998e631d40cac60d16250646677817119e105466868d0f029f053c35681511629053e0a78b10831f34a46958189830a2c3c3648b10830f346c0ba8d1c819f337466d8b57196d002e0058ccb19b1002e0d580cf034a327c0d18c91034232040ce8c71031e06240c881950332061c0058fe71fca3002005c00b181d061e0c38c1c833306646134195832a30d20c8c191188906260c48c54831f066c63140cf834a068c0cb819d033e32cc65a8ca1194632746468c8f190631f46358c5d035a064c0c78c3d187e30e461680cf185506b66268c4701e62c320d5c1a50346065c6638cc9196e06a46578c9d191e31ec6398b4b18e906a665b8ca116a6328a0d3c1a7185205b461541a7831e30b20d2cc9302e632520d1c197034231fa0cbc1a3034a065c0c9818f189e31446248c3d187e30e461680c1185506960cf8c5e8347067463641a18342067c0cd8c6083430674637419f98ae000c62c419d98ca05bc633419b8312065c6294189832206246214191832a064461941958332065461241998332066c7f28fe317fd066e0058c0c8333061c60d41978312064c6204189832206246184191832a06446114195832a065c7f18fe117f9065e0058c0a832b061c60c41938312063c61741898322062461041918322064c7f08fdf17f5064e0058c088323061c60b418f8312307c0c781911fba3f6c5fb4191801630120c7c187182506260c4818f1fbe3f745fc418f8016301a0c4cc15030f2c24608400b960a300a004c009173a002a0bfc0091736002a0bdc0091732002a0bcc009172e002a0bbc009171a002a003c00916f6002a002c0051676001a0bac0051672001a0b9c005166e001a001c005166a001a000c0011666000a0b8c0011662000a0b7c001165e000a0b6c001165a000a0b5cb0b160e2c9a0b4cb09160a2c920b3cb0716162c8a0b2cb0516122c820b1c00b160600220b0c00b160200220afc00b15fe00220aecafb0015056e57c800a82b32bdc00541579502002a0aac88f000d054e44680068273222c00341379096000a09ac841001504ce41f800a825f20f4005412b8d7a001a094c6b9000d049e35b8006824b1ad400341238c4e001a090c625000d047e311800682231884003410f8c3a001a081c5ed000d03ae2f5800681cf17a400340e18bce001a06fc5e3000d03662f0800681ab177c00340d38b4e000a067c5a1000503062cf80028173001c2ce8004816f001c2cd8004816b001c2cc80048167001c2cb80048163001c2ca8004815f001c2c98004815b000c2c880008157000c2c780008153000c2c68000814f000c2c58000814b000c2c480008147000c2c38000814315ec00440998ac6002204ac5610011024e27a8008810f0bfc002408585fa0012041c2f300090206177800480ff0aec000407d856e000203dc2ad001101de0b1800480eb0584002407382be0012038c15d000901be0ad800480db0564002406b82ae0012034c1550009019e0a9800480cb04a40004061824e0002025c0b7000901260598004808f02ac002404381520012020c0a7000900f6043800080770204000403780f60002018c077000900be03a8004805b01cc002402b80e20012014c06f0009009e0368004804b01ac002402380ce0012010c0650009007e0028023000d00760028021000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x896112839d072a3f321cec1e11fa90c2e1858f8f073a3e12185c30b1f310e9e1d38f8d073a3e0a1d3c30b1f2d0e3e1c78f8b073a3e021c7c30b1f29087e10f839f1e2d087e0bb8f248437086c1cf8f14843705dc791421984320e7c788421982ee3c7a109c21304320e4c71a42198746390a109c3a11ca108161028213072638ca109c3a31c8108161d08e4e83ff07fc10283931c6108161d18e3e83ff0e8472641fd83fa07fc1c98e2e83ff0e8c71e41fd8742392a0d8c1b103fa0f7c6fd41fd874a38220fac21f03ea0f7c6fc41f5874a381a0edc21b03b60f7c6fb41db874a38120e9c21903a60f7c6fa41d3874a380a0e4c1c90426067c68281fe8393063c69841a7834e08140fe81f51a05069e0c78d2e8333076c1c7819903a6069c0e483a687b32c341ec8b1887172c4439f838a871b2c3c3a1838c811305bc05d809d01110c360b8830c8587000416583f1058504b60b8817d029204b2228ca4314be28da0dbc1b7161d088e58a845108aa088a256c29f106d0a361468b1e836b18e43bb81b484db09b45b3827089532c4c3cf8bab0f3903fe58f853116ea14aa07dc0fb01fd129e2978b1e894b149c58f44a38a622c7a250c7c31629127e3cd8b12893b1e7c589449b8f8a2c5224cc7c11629125e39d8b10892b1c1c58743ab87562c6a249c001109d05e60bc8a88892305ec574448f82fe15f2246c1730c51122e49c8b1a88ff24d458d447d80020b0a23cc937163511d600185f088bf263c58e4459930e2c72229c9891639113e0b8812c87530ea458d43ad875a2c6a1d7c3af16350ece1d98b1a889b05d435f444b82de0222224c16d006507460e88b10888f05e427b41cd839a2c4203cc00300f111160b88680844f089c58a422984522c52159c007056508ae1158b14886b261458e435f86be2c62218c703161d10be37e8b0e88431c14587441f8dfe2c3a20ec17f15e90d9e1b38b1886bb0d7458c400980122bf220dc797162503e607c8b0c81ef03dc58644198a522c7a20bc16f0bf1104e004858283ef11d423c8b2883bb2c3c3638a4f0e05067e0fb81dd19ca033c6738b0d1996333c65d819f1942032c65141dd9996077219bcecf066e3b42207c76304f110366af87471ac1101600485710b0503f607e8b0c83732c4439f81b8880700bc0b443a7874e312a0eec1dd19a50e6e1cd8fac87f70e6c7d54199833231da1c7c38f190d0fe652f8a3887eb3e1c2708f8887d7136c2658b2887d339f41b88e7e87cf36cc3ea8db487cb2c4c3e7868d0f3d0f8e76789671da10f86002816887bf37c414f8dee87bb37046e18db31b6a369c5bb8d9e87b71efc58a43d3829a11921e7c331167e0cb21e3c06500c206b21dfc2d507550ef658a822b07221194021835287770a7c4158b11161a137c02f81ac876f052c0a48b1510562c421dac96312be2caa143c907050e2c7a1d8c2d50a7a10921bbc6cd0daa059a14fc29f16190d8e108820f02c90d0e58886ab068507961de89671635077e1b18b1883b31b94373816683530fdc2588424834b05b42d641a38dc21b640b3419796261e7c5db879a832324344848166830f39f41bb8e7e82a32c744c48be91309002e1d883b5030e05440ce8d0b0322077c0ec800b032e068c0d28ceb19da06a40f28ca319ba18f463a41e598f6323c0f28ca119b6320c0748b0c83cb32746458c9b1962330c6658cd483b3076465581e5019e32fa0efc1e5019e077c6618cd7001633b21dac18f1a690ec66a38d3683f3063c699419d83f20ec40ee8cd7033a077c66243b199d207746658cd283bb06746608cbf0352067e0c98ca6833b064c0ec8cac832707741d883b5033a067c1d38192876b066463c43b1871e32221d3cb0d188e018c62443a59bfa001c6ff43a39c6e001471c43a1963a391445b8e46873f2c7478689b91e150e767be84c31efd0e6e58f8fa90a7e3e9a1cacfc902fe3f2a0f0cfd100123f4a0efc1d9196207841c781a3191907660ef8395033207621cac38f19150e4e58c8e2b05ce38a21c8c22316290e3e641809f1909073e66d8cdd039719bc334816a80d32c440e58069039d0e362db870687171a8439c43899eba11fc7af4383829e027c3dd822286f724c458d43798f2a2c4a1bac38306f205a21b2ca33178e28ea1b0c52d163d0d6e58c823302d20aee02a82ba86b3273c4e8816686af1c045874085921e2c72015c331005610b4212808500e205a21aac14b04450d4e237847102d10c0658c836306ce2d145864099800a026404a830086a308cc195427784da09dc5bc8804869724cc58d434993162c721a3ca4f14a20b541944345931e2c721a1c7331621071e58d815512660b640e3434188ce2d7c230406380c62c6211fcdb3047e36d219ec6710ce62caa19cc7610eba2caa19bc97512de05aa199c9db13b2059a192c36116310c666b28d7a81ff03fc586431592762c6a174c3ef05d10c4e4ad8bad12b10c462428b2883ab2c440ea8b5f051d0406586829b02010c36344868086173e440bc8f9286132c3414b810085ff2c3417ec2a102010bee0808b0c85f305ac42f893a81f72c345a680fa85ef1b1c51b409f813e2c3217acea11d6d05de78c81771e350bae7d982ea85e72c3414d80fa85e32e2c29742ef8f922c52176c3f70a510b4e1698fbc85d70b4c7dd42e98a7a14c2092cb0f0e02)) (q (ReplayFast.packedGroup 6 0x18bc0b345f18296113a2f7c17d030205922f6c14d045517ae0c5818d02c917a61ee8d871b211786587838d0b6e1d0c2f045e78fc61f7c0b545e58fa2065a2f1cb0f092a17865da83568b5f26742d745df80720caa2eec36f007e0cba087c965021e255a2edc81b083d176614b80bf04e1175e0cc81af03e60c640fd840d1a9917564ce863108b10dae1b5836d1651174e11982df06cd174658c83e91d15173e6af875f161d17361f48e868b930b4c27582eb0b91171e3b98b12801706bc69b85c700150fd6793840b1e5106be58781af162508961fa8b1883332c3c0cc85bd0449172e77e81031df517267e381e08b8f067c0ce453f8a7e2c6a2e2c4d3095501460288035089117060c1818514650316062845883bb2c3c3a186c703b916fe0b383330d520a622dacb0f02ce0ddc34380e68b672c6c16c85af8c160d2a18acba90629013e01a804f0891135626a84aa8b5b293c15f45ab961e295434982bc859b0b341e645a99622017458884df029a06040d64543961e1b1c2d241278836049c24f447d9626206c2a143cd85c211f2081c3cd135a2c6a075c10301d6195a1b9c37302d1169e2a985328b4b2c3c39f868d036e2e8c24a45a38e7e05aa2d0c2d71ecd167e42984928b3b07b42c0459b9ea23d8a2cccd5f03de35822a2c40d1a9a0e4a0d3c4bf0a8a123a0c9ceaf1d863b62067c193019e069a2bdc57b1625165e74385959cb639c22c9cd5f0eb635822c8c56706ad163e2ae842c88c311845c184648b1b2c3c346875b0841162e79f8f508b130724100457d96220d0c355857c8b0f36246c8412386ee15fa088c123022211e22c2c68702cd160e02981cc8abb11b42ae4581850209ec594457f8d0611122bec0df092d15de3e685768af71a4c58745798af22c32223c1ed088d15e614d80f68aef1f4c59545759d6615c67638edc8117022c225456d9dba3bca2b1ce1905b2386a171c2e308f910c65878563086115ae14b82c081cf107c07384208acf290c5268b2a8acb16e4527874303bb07742b1cbb306ad15867aa8f6683cb07940b4455f89d2138c16984eb03920bac100455d88d62ca22adc7d102d5155652786c714d628d22a6cd911b4d10c621784310506062413745478c06105a2a1c68d0835150623584cd08c90be658d827d04f2182417c453f84f205ac42f848a8a772c6c4318abd069514de4d485bb0a63182c40d8658851709ec145826e8a5f09ec14482708a5b152c594452b957e151c58d4529901a149e36188048a4b1b3c365816687e70fcc1f881648817102c58f432b86562dfc197430d8d960c32291c80d0da2201226bcb1b0c12127c091847885df0bbc5de849a85d30ba458f44d1841a082c0b244cb8812101c0b244c9933e0f3458d44c79e763d4a10ccf2d1e020862262ced51dd513067558ec4897b3aac75f44b99d063a621d2ce571cd90e861d283a0896f36e46e744b59b723752259c2031b4512be6c68da287bf36346d441fb83f635ea0c7c18f1aad0e8e69e8d56873f063c6a843939a7a354210bc1fd1ec2135c7a641fd83a6135c7a741d383fa074c2688f2e83fb0e7c79e41d383a608642658f0283a7074c2648eec83a7074c2638ed683a7074c2628ec083a7074c2608eac83a7074c25e8e9a83a7074c1ef8e8483a7074c1d18e6e83a70e4c0e981fd042e38821c9c3931cb1074e25781d30972379a257c455096e374222ac39d096a36ea1cec20309663692101c203095e363a101c1fb08aa35f20fdc1f30406359a0f9c18f03f6354a0c7c1f3031e34fa019c00f001a05b402d82ab00650b9636b89cb02e21a9c34582e482ff20740bf89a714ae2aec57a439b937e17721caca7d0bb5085657685d88327064c10a41a78326333c0d3839d19c507ce0c981f3072a3342185c30b073513b618584ec89d313a427645219eb23db228fcf5b1ed514767ac8f6a8a373cd47a445199e6a3d1a28acef7043d144e7668ee28a1f3b2c771450d9d9a3b82284cecb1dc1141e7508eb88a0739e474745019cf63a3a27ece7b1d2113ee1098e628363376c0d844f99bba06c227bcdb11b8913d66d78dc489e736c46e344f19b063662005c00b1ae5085666781f2832708540c98ca8842b329465e41e19f820782100cfbf03c107e67e08fc483933efc7e2419d833a356a005c19d001635720cfc1c91a81067627881f9042a08040cf819d1a1113c60e48d4489df07246a141e19f860782169cfb505a50e6e7d2839a89db3e8c1cd43fb9f420fea275cf9f07f50c2e7bd830a89d33de418543a79eee0e9a271cf75074d0e3e7b9838e89bb3dc41c744d79e720e7e2688f2a843f3c2410f421b9e0e086a0bbcf0502ee0e7c789417782ee3c82268c4cb09a23bfc1cf8f0e89a305dc78e44cb9dd2132676984c79d7a131675484c19d2e12f674083df9cd60e8e1c98e548427389c10942059c4a08120ffce2303fd0e8670f81fc8727085c1d083a31c3a0e4c71643a3874638ea1d0c3a11c9106c66f681b083eb37ac0fa41db9bd2076a1d2cde503a5085e25c8217074a378c1ef8df2874b0e9470044b99b9a12de6db84b59b4212ce6c584af9af211566b182039a9e07ee0c78d3a83e733840d3418f873a063c10181fb1a02337c0f9418f831e34b21cecccd072b329465c419998720662112cc370331078611281e1072a3f3a0f0c1e11fad) (q (ReplayFast.packedGroup 6 0x254a249c1670cea124a3aec75d0197328465180cb16191c9e6c98da70e4d1d9e37b8e7486f72c6c4d4860b06f51d9644f88a502cd1d865c883608ebf1dd43bb81668ebb332c0674757899604b2222c6e508891d56013802f06591d4629f85be86eb39f41ba8e7e8e9f076c6de8dd28e970fbc1d8473d933a1cf23a4c6ab140d1cf6305893c83b717d40ed43a18bea0e820fac5f503e913e62fa84f8836317d40d8473b8a7a0fbc2164221852a09aa10ec221043a06b239cc5bb161d1cde73b85d08e6b2c3402f85788e67274434545879b820f741f385868e63130c4f3840b0849179e2f38b128e5f357c3b18d608e4f36fc6c384ae86e710dc7a541879cfa39fc0c383728c8b12545d184208a7f191458940b3816602dc29f46078c0e2c6a391c7410e8a0a12035cb15052e08a403583908e43134c234471f84f217643088290835306a4258807180e210b2303c60704f90c5658d896106291c765868b1501360a5c1848049809208a2389c09b0d6d1c3e58c8367168a077a386c35b09920902226c68d0f9e1cfc226470b9632137c02f835c854f137c15345f59bc21ab46ef419d8bea06743838d54833b06746b647079abe35846a68b6f1a951c16587880d08fd0a9e2a982a68c03180420b470394762f0c5184701804600b40e646ff86c619f4227464b963a064432546fd80020d8c58f44f7961e16dc27b468f961e1cfc34784208df701cc119406380c62c322f1c1ab03590c5643083148bb309e40b5887912b513de06f85e28243048432b44f389ee13cc6d98db51b56367c5bb8d9c8a3719f429e80fe8a33081c2ec45158a2a146a10fc21f0a3507fe10f851883b7076c0ff45f5833a35ba28dc5f50a35084e2fa8f44840b08142b182131cc91be61028e608def081472f46f38b7a1c1a36fc0cb161915665708559162913862708b188d5b2084589468381962c3233fc6831639199e1ac86de815702ac35645d5814e028c45a867e8a8f02a42a344d789ae2c4a2bdc66716390a0e141857b08410fc62ea8b1c859b0fc416643d38aa60f4a052c0ad01490b2620382c8834f0f240d346cb8eea1a1c36584448b9f173c6b043a389de0e8a378cb0d013603f236dc4c30db51ad645086e90d691bbe0b8816489cf1dbc27346ed8aa62c52375c8b51166059a374c4bf09762ca210dcef304351b9e20584188dc3060402ec05d08911b7e0b381a30d4a1db434546db88d610b236bc5bb0b7a0ca2369cb0f0b6211fa345c68b08891a6655d841c8b1f123c2c7457f8d3215fa367c427085a1914261841e8d93081c2d346c5814a059a33ec3fd07fe05922dfcb130cfa106a273c6030cc907c6588805f09ce0a3c0f881eb1651029605480a50eda16fa11dcb1d133a08ea35fc0c70192059235ec35906c91aee28a851887870f0c1f18b1a8d7326741a446b7961a03f45a282fa8bef3b640bbc5f71dde05da179cb0d00be0bca32fc65d173e197a2d1c7430b451ad645b833106d62c62207cd5f1ac2164c20746b38992267458d82d507510f0e76783c31da11ac666e8cdb02262c32357cab7083915b6763856d04350e0673e83811cfd1ab61ac885b092513160a7830c86fb39fc1be8e7c8433131410c46a3963a246c21a46a18c7618e41994697933a264234ac49b17721282295c52b16251a26238814508c11a0e33a8167116610d231bc6371946332c06746818c5a17fc3b786648cff29ac0d18a308a8f09142a3467d97920de233dcb151b3a0f9c33ccda71b79176e58785bb0bb516be2d78b1c8c372c7431b861a8b5f117c5d88434847f16bc58d4235847e08d4594446588ba020c23246779626206c1f2449796221cfc34f84968ceb245448c81668ccf22cc48a84588ccb24643098416879b0edc1dd42c9870a0b2418183cc8ca700e419441f78212042c0fb824c87bb370c1ee8d9d1b4d09ce1398b5104d5194606484488c9b1b140d2c5b10349192e4ce845886233d747af8389062119266d985e71b690ad64b382b486a312c41a843bf899226741df8b1a8c8b1a54587464189920d2231ecedd1ece3bcc7aa821b0c6b17d47a143af96fa0eba317c14b08c1181e303816a8c5318ec31c816681f303dc5a780f88c4f027c4a84625813e2552311c05501f51886407860b0cb10d46182835080570b54015461f90fe124a113cb1504562d34113461d80be2c3230dc9a308b116b653588a10b59186643c89548b8f0a840d640418366010407b42098b8e082458a46179346114a30ac2cf06611836084810b165104fe09f844e8bfb021c0b4447f961e1a4c524841e85db2c7c29e82ec85cf0b9c58c431596360c5423f455f844a157a0fec5cb07ea06642b181af03f914562e5851484330fd42e5821889bb089426e41d3835e0fd42e581990ac6074c7a941778b9605da277c1af09dd0e862b183a083ff158c0ff4455835e066422a8dd4840b158c10244fb8ac613ea0cfc1af033d063e0cc81af031d06760d7819c896706bc0cc84b2873b06bc0cc839c873f06640d7839e8bf306640d784551b9d07ee0d7819903f507ce0d7819903e5033e0d78199019d080e0d78199040636a2278c00b09e113a611284e88617089418544ed844a13b21d3c225074d138e11284e28a370fd428d451987ea146210dc5cb0435087e2e58ef9043d17de1fa8f308beb0fd479945f38c56) (ReplayFast.packedGroup 6 0xe8c3ed47318e6228c2425c7ed0fb121266c8867a8fc32c6473483e90fc120ce41586dd108900264db8add106600223e0cd9d0f822c520fcc1f903c1211e4508a34908b203c3c84843813e03e2420c52b09451a7634e8cdc8fcf12d43f381da8aeb1be473a420d9d1615d2044c20d011120fe66e833d19b508061ef872683930724100483d8cf61ee241dcb930831207e06783928fff3a2c37947f39d7612f23e3c7f31d5d1f065898d8707ce1f02026c04d02c91e7602a80788f373b2476e477d841a1df23cccbab09151e0e04d80f88efb2c541508250815f02d405786068eaf18ac3be45f59abe17d46b046ff8d7e2c3200ac01500261bfa27cc20f00261d5a051c0a30f8d11164ed87750889081627c8204836306c410244fb89f213ea3b9c1b109f507e616981f883930b4c0e445078f32141a3a8c7991d691bce3cc8eb2833b06743ce41f59bb207d2352cd6b0f3511f60aa847c82a7054c58d461d903e2c7a28dc51b163d02ce05c80b281572c641ec861d0649029e05380aa8a8f028c2a34429939610a205ec76d0d4900ce05e80328a7714ec58d46c18ee62c722bfc6c10afd1aa629f86f2861b1e0c4e586a90619070e03181c2837f018c0df41bd80c606f2211c75108450e863ff83a089031204241824c90170ccc40548398cfa207a311cb0d020e188a0e5c6570166072a2c4c5891ebd20de02a8119036520d64d586ae8bf317e41d04831890612040b44487890e3d72414c82b0ed62012410c391008608aa3f8cdbd09691c9e3f887268c7b3aec76144559d7618f20edc45503b5207e29e82430945205e33e8418872b0e5441d48138c5a18c40b342db963208cc0b482db056d158e32c85628c332b7c2ad82790c311b9e29e82430dcd122628e848890171d943d6816686330c641ef41939d4a064a401cabd0e79200631686ea8fff361c2fc47fd9332228422f43f589c613741fa47fb84660cba12cc25904c20e422bac7990aea086a3cfce890f3d1fe61f78b1e8feb18e437547f39cb61f823f8c7e71b791fbe66e811919b51fb645a88b30ccd1f1e05487c68d3b336c08d869c823f14ac29e811e8c0318040b347e787ce367a3a9cdb31b6a08e43a947e5854203da0c9c19302ed08f66d98db50c9208f411c83e08fc736cc6da823d047208ca342c2131ea9071603181c488531db4342442388522e4421146599ca62c6473483e90971038607086588fc339c43eb47df963a266445084588fbb375c0fa47db9ad21e6a3ecca3517de28c230ac3690c291f5e743879e8fab0e4c18c47c9916e2c723e3cb1d0c5a192a243c4871ebd18f628e8ec70c791f1618c8d928e631cc451a434b93e627c41a543fb863212ba175c3fb05d51f0e72e8e708f8312bc25b47bf82ee396c76c8e711d861ef6743879f1d5d17362e6879e8c7b18f40fe47bb800a073a2e4c6351f3a17223dccdd303b51ede18c8d931b4d17267aa8f6709c617223dac4c314711a7608e8b288b2f165c3cf45618a3a18d4244c56103f9121e243848902d11a16354868a888b1a1434e84448b8708542e147b38d1a12a2019c03900651ec635386ca8f5f2aec55a8b2a89730e9425c47ad90ae187a3d3c28107a2123a3b7c76d0ede059a07cc0f91619127e6d9849f1b691e16353829889af0f644ac447d9626206c23e84d702d5164658782dd0b21167e439859e824b2c3c2dd8a4f02491a3e58786c714921a3a39fcb0f0e7e1a3424a477d8f0a1df23d2cac916551e5634985be8f0f2c3c3a185b706ad1b660b886ea81c3038432e45979cd22c6472983e90b2d1a9636c86a50e651e064ce86588efb184c300453b8c1614ea3a9c49f02d10fd618583fb07e917367348b191cba39c42e6474d90b60d2a2fac74d0ea605aa2ebc17302d516162c287950cb904460aa811102d5013601a804c8b97036432b4589942e286459545639d623b0a2afc85b047d13ae66d86b10eaa05a21fac2d305d616221c7c4eb05d5089658f85350a96129a10bc5350a722ca2065c77d0196175a0fec7870abd06be3be80cb0f0217d40fe41998f021df406585f5044a06bc1fa85cb0ac6066410b838e83a71e043be80cb0bea074a25cc78109711156065877d08a9141e3c0850685eb1e0417a418f8196063a259c0cb0efa12ca1cec0cb0efa0e721cfc0cb073d17e6065877d0bf107ee065877d03f507ce06581f2819f032c06743198efa0c62101c77d0196080a278c77d09e1002e3be800b1b06366a169c78705a50bae3c382ea8f3f1e0474e479d8efa36023cdc77d1afd1e663c08e9e8a7726a429d415381d609e40b5815309150136026844889472c7c2518b730831049e093827c823f055408f452d8aa214b22adc7cf0ab51e5e58e899d0c6611623cac103065104f609e844e8f2318cc40245c98f0e13b42e4478d800e2ca23c5ca490da228ca20ac415064d12d625a81da8f132e14193402d80ee05a2011c023005a07523c3cfaf0ab23ec23c0ce93163a246c74a43dd9b5a0f722c2c65d1742198224fc7d5047a2c5220dc5b10b09047e20d811f093d1dfe58d88ff133a11e23becd75041235da2f4cb151b3e36ac2f44761963e1d84252477b8c6a3d52329c3cb0ca512de25b83a086a305a401f83508ef30b543bc45bd8b7a2c3a3bcc53d08591dce31889a31146114a3b8cdb3047236d23b4c95517d6)))) (q (q (ReplayFast.packedGroup 6 0x1f8475743f391323b420c8c191018e2c320c8c191161a03241f945938ee20f8432444ab8dba29ac518444b93b21c0a20cca550d26176a12fca4f089506460c88b1b04be14f458f425f84be2c7a09fc4b10b8904c6098813e879b2c74450861a84cb1ac42c987bb0b31097e58c826903222c6c5868b1d0192099412f84ab05e210641218b130cb60f34376465b908a1dac2a98b148b0b2c7448d82430db2116225ac1e9165112b626184b1147112ae3688b0e88ef12c426c84aa84af19842c241d9865a16f41e7865a83232c4c0c88b15161a2c7405b880f133a1a0c3b58b190af60764120825710090646587826908ee097c58f8b0d163a1a0c06480c71626267431085b10c1612b4408887703221a0c12f826908ee2c7c5898b1d161e267431085b10c1612b4408887700021d7c47f811f0aa6129a0c8c16502e2192c0c888b30ebe047c2a984a689431dd44ed878483b7032c6c384af0eba15141008b13096a076c24f8649000a166223dc29d0941095e58c826504ae2c4402f84df110a06b417083b70dfd11de05f8b0c877b2c540a683bc827b04c409e41f783ee11dc23d860c8fef14fc1d84603893e180a167c2cf065d007e3418434803b007400f8b19060a08cc16f84d30e1d1eb611c84a88b572c3c2dd85aa8c070f9c3248b1500061dc40b441d983b21fdc30189050c26105a244c9d90f59112e45088b683ff3e743a88ec71dba07fc24486351dca086a061c44b163900e60ce875d09dd00460618039002122de3688880916322dc1bb88b1116a220245bc9d9116628ea458c377066628e2457cb1f0aa22c7c2b78207094d175e2c985d70b3101b603681cc91470d8c29948978d8e29ac51c448189021832424c2071626361c424448f8502123a17bc4c305ee2c3a3fec33700060792225c8ff0ff9025e58f836305d9023604680970895224658f836306c121b658f853d07de21b241dc55307de1a222e9c5d302d10a0e52482828fab130c258888083fb3b2428986bb0a3a1f540fe47f382ee1fcc76d4361963e20ec1b043af876a22641d7487d829e05341ed47e58d8e21f2292cb0f0a4a107a3acc2a100be075a330c5bd0cc1032e0658b0e867f06740cf8d36837716f40dd433986722c3a19dc7e51625080e19f833a83f71d6458d41db80ba076a091c0a9024501760fd82028023004402e4077962a0514113807708c120ce0fd88908d3702b434d413b912e2c3a007c00f027502de3b58832815f02dc05747ad92021eb200ac00f002917c62708a78894b102410585f085e32c7c17884a48d2b1a5458a4089870e0222437c7c911450b0e18182c2811702ec0454867853e21ba41ac3d910cd208e41188348eaf24143ab44f9801e13e20f2c1e51d9d15162a28b0e8c1f006c00b859886bb0d9c012835c8bf717ec30748ad87c63a9c25e44ad90220382233c175066d118e2338b6108c50e56256839503791a6e5878377149e1a6a455c76306ad079676883c303c922a6587881b08fd1a6e34385da82471a6c091422f83d6066a025c04b008e08ba453c24d046e1832440c881146922960a781ac910b2c6426f805f110a1c2a044c08f0111228e173835c85870b84161489d85be0a9a177cb150aee1dac177489b9d92144c35d851d09d207e41c784e30fab3d9c7aa8635043618f476f412b9a962c445878d37081a1f52094c12b0252066a44cc96b12e62caa317c5530c5d21f64e2887c912f206c39f427f84fe1292405c24d03ee202a44ac3e31d4d21a64348168912705a416882a89123080c3dc46278c4e0bea447cedb02ed06a616a81a8911b05a411982df0e1d222e39986ea8117025c045486d90da2c7a444cb1909c206ac443c35d110b2e141af4883857222065f98a3290fb29ac51c487b82ca0aac02ec5ef00b90ebe58d83af0759161e6c885e91b5a161a30bcb1d1142185a3fec7fd16391e56589881b0f2921de305899d0cb921d63a381e716211c9e30589a91279080e3ae84ef1aaa1f6c6c982030e4e2c4a20bc777082d21ce5248a328fcf027c4ab47e5873a1f9a2fccd9f0bf116262c48f5c8f072c3404e87e48c1f183c20b45999abe3584587840d162216643c1486f813e03da149cb0d06a615740298293022a06ca357c99b0d5d01d6182807490db154c157407580ea2c7a434c35310170b7c23343258b760d5a050c0a10dad0916122880a80eb060c1fb84d90ae612c4255406f80ea109c037806703ad01c6038842480eb01d403681d681030c94040835c88d30b7c234486785ce0d72392c29f0e49219617a8508906b294c41a485f901a1a4c210484390861da219cc9630671217616f81688f331574231478383ce05a2127c2a1049d0bfe04e82fe80af015c192433992be09e42dc833883c7078c594413b826204ec00a423184620daa273c63909cd166e7a582d70b351d6617c82790f311c960a78725035912863ac83b486772c3419d878304650ce619c8356893312642508bcf16292166375899090af0b9c0ef4831962a154c0a683908bdb2c542a985ec8cf3364433c87b88a8b0e8c3ed85450d491c4e58681050e251a760a1847108c108066c38d9104022c4a2e1cdbd03e9046666e8cdb02321ac4418869c838b170c0e2484d8eba2132177c2ef16290dee5f3837a90a73a2c2834851896e0f9c589484f962612cc1f384b6909b) (ReplayFast.packedGroup 6 0x136669b84ae86ab138426c8a388417082c1aa485f90be2c3a42ac2790ed121463ae85e88b57206c2d54613855a0fea1edcb1510560f6a1c8c09f0c262c3458a8297040e0e42215cb130c162af43ca442788562dfc21345fd8ef201c42fe484d9b4e170a067c0cf0fb61a94383881e8a77164c6aa86a5095634e440f437b86f62c6a278cb0f1a6e1034426437b90c62af41bd853a892713c424947b587be1d74279879f0f6921261ef875d09e617a43da46498f921922172c9cb05c9063e2c9818e8de73a3437947519d1a1d42283ce8d0a0d1be6745875086bf1be41af48278df239da37bc6f706bd202637b8e7683eb36fc0fa47b99b7e1ee219fc33f1b29201e19f8d9680170cfc005419d833a36523aec19d1b2d0f7e0ce800a8197032c1ef44af819612ba384c0cb1b250e8e3ae83a289df1d7427740cf819e0e8a05ac0b50e11196e42a816680bb017432d46198f9e186223bc30508ed0cee02e833a900b1b0c41388091009171e2e38b1c8d37232458e45e394d6178a008c30700210bde25882f6824702b4091402f8c2200ba229c4531639122644f848889a702a434d400f82fa003a058c0b109a507ee2dc88cb118e07ea39bc5450e6e394c58e89a31142114a3e0c24b05f11cde3198b1c8e13168c3468708892713cc24945bf8b7e372c39b8d9703621f746c385868f6b1f740d84493892606c22c9c0cf09dd151669b819f033a002c6c38d9509e613ec2c385930a891e7e58a8d9d07ce23122c9cccb019d127e24f860f0e5e164a39cc2d1079d1cde0058d9709e51b2631988bc8bf30e8432c439d873a17e235ccb1d134618cc22946458c8a2c3a34bc7390d9d172e06a85ca8cf718e431486eb0c3d189e0d983d90c4d139615283d709c917e642885f887c32c3402f878285df290c1fc40ed904a0bba036c0ef01da01b412641d38d621fbc1f081ce835f074c0d78f648c6f2c3405f82970e25182658680bf0c45160e58881ef16220a842c144db808a107a246c76b100e2302017c6090fa225942464025804a00bc07d43a58f3e39a41d2441387ae136c20946219622017c26f82548c370b842f545e785c20a9a2e3c9b10c3516fe0ce875d09dd155e182818308ed149e31986208a271ab4406827089a702e42f34405852e134c1eb8557080914065878a49033513f67348b1907d2140a1aacb150aa60d52255cb111a96103409644938b0e1f72233c6b9163908862f7822088c71d7c294444d90fe124a204c46703c90fce1f98ece87270b7c237846286bf13f47348e74856f361c2c342ad8eba0e4a12dc14d0f090956588814d0b8d080653586dd0f6907fe6e588490f7104c647f8696825b35543ed412b83ea212208cc6eb066612aa07ac82b0a4d03ce416857681d30fbc364403996322c7c0748f37025604b458e85731ede15bc2b48b7504aa098c6e58d87163e00e46ca8d370c6e15142c387dd079a394c37b800b09e608141f4850105920b5c7728d9116261b7c7a58f9d1cd239d47458507161a02fc06480c70d7e32dc0988ccb01e61f240fe8681162a154c0a5862f072211bc07a809b06b503ce229899d1d4e1bcc44d8eaf0b2e1ee433d82010c5e032c235811881d32c645898b1d163e04ac2b98b0f10361b1c3698a4901e61a4c2108747115216f40968b7504aa0b2458686bf01d103ce34087ed0d7903a658a8553029601dc1158391008603a407980f5046601e415b412d963e102420386bf161904ae58f812b0812101c35f8b0c825704ac0648b0c82572c7c095820f06c6090c1618b1882572c7c36f8b13163a2c3c2e88b15089a14f46e58d870072365469b86370a8a161c3ee8d9106be1ee437c8ebb1dca002c27982050d8e0d84121812b0e6e39dc27e8507025907f63758b1902e20b240b2412d96320b5c79b8f4b1f3a1f843a88ec70a2604b41f18ea71d5e096c0fe412d85ae3cdc7a58b190fc2096c0ff412b96262c3c40d8dcb1cb6397472987c1055a04ac29f812c84b73dbc12d813f860a04fa226cb130d022c3c40d86c70d1e178436980bd14921a4c3f6835902ce066c464885502d618142df8ab30e461132401c941100521564388855092523264d28452856f05a416f82b6918b36ac6e04325949e0c92439c6d306b221ca461cb1d08a60d2448c86ea879b2c7436f83cd17d6185a34fc8a108a5113634080bd0cfd0bb634f844c84b72c7c2b9818b031a096c12182ec8ba32c7c10386ee86bf2c7c42486ef0cf50ade58c82b706be13842e848c1904a20122ebc72f0bad22664ce86638c16198a3a4ca6b0e910c363c5830d0dd50b1e52482c68c37265c1a445d18f920c143ec44dd9cd21be473a84fd0ba20bd43798ec70a261aec28e8edd043618d47aa8f6709c60c2c0e482eb09ba3d8c7a88f3f02ee3b6430d8ec28f1b3b3c76883b90f1a2262385cb1905c21c2a3c2c785162122fe40886d10f211f2e0b5855b0c221f2a45ecb1d133a1d5c45dc6eb08a52296588805f0f772c440a4878589be06b237fcb0f0b7610ba377cb1f0aa60bc22e9cecf07723b4202bcb190466137c02b85d28ddb1d9451946e58aa213962728412859f0da41674187963239a40c385028db328c425584e10359186e72d861a88a7114c5f584588d071a4c384465b9b0e0cea214c6e50851192637582db0ddd0b9634582e51149178e27085e28c37)) (q (ReplayFast.packedGroup 6 0x5e00b801906e904ae3ae82b70255076e10d8f9d0ac106f616488c68207040c6d341639f3a11520aec319115505666cf85b882071c2469b40d583062c3c375878a80fb1f1403e402180422c6403a402782b21e92010c0270ed61fac3f487770eea08244078b1d01b21bac2298103133a2c6c0108873161d008658a8b1f0aa60a7c0a688210bda1cb403183ef10da14f416a83870d462c6458683d902ba096c26f8885039a035416f8073037a0e540b4805704660e6c0b18021055629fc193806509861cc444085f0837f1f5c3a841bb861e0b32013c02701b32c7445086b8804f009c58f40c18d3a21a203fcd870b0d0146221873a804f06fc41688e90e5a2c74340807f037e2c74340863316322c34416805111d21cb414f880f00c62c3c368819104c2099c0608b1d161e06fc474806303762c6c1f78b1d105a009c13b40c1914a1e1426f83ef1192053c4778b1b0a7a0b2406a81bd073629fc0fa8b0f0be2290c0ab83570336030429f868701b2076c21341f583ea1f2445986eb0d0e0a6450f85250b7a21ec1c3808d055e08cc22b81de83eb14f41f78a3509861de421d843f110a0f6435182ae83b710fc44241bf8e5a2c54028829f00c62c6412d826680a3014458e407d9b3e369c33181f480a31cb4474805100fa20b4340807e81b30f6433f407f901e2c3c3688a490d2613dc369819b037e0d641cd830d058e29fc0ab85f080fb01fc03e840b00a223a4396880f161e1b445248693058e13dc0cd815b02660e5203fc63300a21cb44078b1b0c162af447f899d062a036430386910f4204bc413407d962a2c6403e8387070a1cb414f80630bde096a03ecb150a7a128a028cb1d07de203c03e8b1b161e1b4406a872d1a9a332c69b881f032201fc58683e70a7a0b547538f3711d23dbc7298ebb0016218c40384f3053e018c58c8ee504ba0e1c1c285ef004e3d2c16b87bb04b623241558165118e21ec6ce879f00a232dc2de84fb03ca09943678da706a6170c35881db09b9097603e8b1b00fe203c587819116321b4429e82d500c60b241b082e9112209741838449077616f421d86ce804f18cc46c85c7101e0644340853d05aa0a7c05286eb08a61a6c35188b702060f642618a4311a601041d8807101e608cc29f8327093a009c0ca85fd0d6509de34086330a7a203c05286eb08a61a6c45b8997077e130c5218577032a0ec429f849c824f231c047cb1b0796023c1d540df8aea237206ac0df01aa23b424a84c30fed03a676783c11da1034e261841e80ff1cb403e8b1b00c60a7c03f8b18810b1d3c24f88aa80ff2c5429e825b01d20b24379407d87de018c03e8b1d010a2c3458c8633133a06441208579110a00ec17088f10f2d01f658c8b0f00fa09dc30580630766035458e8b0d163218cc4ce81910482097433b8867110a09fc173885480fb01f41fe8277162a2c74031863311fe06442f7846707b21e0a03ecb0f163201fc069807d1639034e58a8841094614f40938b1c80ff1cb45878b19162a09dc14f85e70de60a7c58e88410aa6182c31988ff133a036423e85a9114501f604286d1162a1cb440780630c6626740c880d9104e1e5c2338b0d026a1f2406983d9113221dc3c188d510ce16f406e88f1036a01f403f83330652222425641278c16203c31988ff133a036409346f3962a081c2f7803b1061186672d86f284ef0fbc58c827711d218640dd8b1c8c332c74396806311dd06ee396861903760ece5868b1d0c6626741d9824111a509de13b8b1d0e5a18cc4ce80d9101e209c0dd8135113109de13b8b1c8c3323fc30c8b1884cb1f1413287088c33029458687570c160a7c40780630c6626740c886eb10b2036412081b3116e26c443383b314861bd430c88250f4123be58c8b0d053e18cc4ce8191048201040d98b19161a0a7c1dd84df11922214011845710d109de58a86d1101e18cc0c8820711de09da478cb0d11aa219c1d981b50b7a1bac0b8887a91df18cc4ce80d916321cb4407823b104e0f6409a88d501b621da474c8e90ae523b606f80d506ad23a6474818291d71bac32d816a91d311dc58c44b59d9e3b4420483c1077212d22dcc7c50b71237e3e28318904f2c74319823b02ba0e52158cb0f0d260ac20bcca1302f106ee06081ba8de7209c37946639b0e0fea1d9c99d0c66203c46f852681b3036406a8662837703540dd41c596360b5429e83b2837707140dd468b93961a2a1d5cb1b05aa14f41d548e79b960642412c82d104a1eba472cccb019e361c6c88da716262c340ed87f10fde08f2471c20700d5238633e842c91bf043444c48dd87d21ffa2dccda7115507762dc81dc80932c3458a809b0091236e1ec8622849f093c58a48d992362c72114c29f105608a221ac7c907b210d246bc79f1b12161a46ac19105e5234e0c882f29013396c40448d1961e293c3c34663901e198a23bc3f708ed012602486b6919b08442f544d58306135202cc05909a1228e29e88a29193137c43844ab874612ac69c453b9a9614ea379c6f305fb39a47384021805200840e640bb961a027402f824d01760bf2463c01102c91ce61b4873891830dac196470789361c9424c43a387461f6c3528707055922ae6c388ab162522f61fd87f091571d3c3dc83e71b3e0fea44fc54b0aa20daa44dc5b9115521c6588805f053601a2431cd37019d) (q (ReplayFast.packedGroup 6 0x3a9442983fb0ffe1fc42cb8eaf00b1011658e802b0c6608ea00fcb0d0542017c0618203007e01e40f4801f07ae0f541a68b2907a20caa00fc62300ae1f2400f402f963a2c540c884df00561fe4586805f01860f641798579020e043404f80ef018200bc2ac8b150ed62c3c368880d11fe293c1838847054a01144db833912aa0b9c44240458272255c0228339039a056c43e402b961e00aa048c0111636090c093408f82fa004458d82c90486023c2f74047813e1cd2022c58d078100ae58f80d5008a0fdc58d853d161a2c6402f80d9079612c416a81a9060a1854015824d01220ea4023809a82c711542d084e303320c2c0fc404b80960ea2080c19903f103467578058819b12d400181e2810f15c417a821b0a1a1dec28a846308f501960cc81c880c33aec02cc3df1d861aec22684a2808b2c6c58f853d161a0f2c16a8045012204141d480471632017c04d404596362c7402c825f07962c3458f80d5008a2c5404480cd12360e1458c80610f92021c33e85df00ca08ca066cb0d008a2c5458f8b1b01122c6406683ff07fa231a066cb1516362c7c29e855301fd026e0c88100810f2c743e4825f01aa0e145868b1501120b541e586d10a7a203401584c300ca08cc19785df09b6090c268853f028e113c2f74065801e231a030cb0d00be0a8458d808904be0b541e586d10a7a2204261816300c200ac1d883a9170a0aac193814700ca033406886d903661a8421a406185aa0f2c29e82fa808b035458d8b1d00b2097c16a83cb0da22c7c29e880d0ed602940438387070a2c6403084c311021f2404d85dd032a231c1d483ff001e0112030cb1b01aa2c3402f880d0ed6064416a83cb0da214f40b1802b076201c45c282ab0a7e0c9c0d0806100ca00fc2fe8169075200140ca80d1093a0bcc3e8855b069e168c3b181d0810f02943b58b1b04be0b541e586d10a7a0eac0e2808f032a2c6404d888109860bea022c23302d20cbc04380450d9d0bee0b185fd04ff00fc1b7832682c70b541ff867d0556194a04dc7f50cca1baa02ccb0d16362c7c29e827f070a058c0a68553054203641e582d5071e0244082809b0752064417d805900950e3e0c88b1b05aa0f2c58f855307de2c6426f883b054e21a42ee834d0c45058e13f8b0d163a1b447b78ee516362c7c29e880d162a1dac0c88b1900be03641e582d51a6e03d40b18091020a13a20b1cb1f07de2c6c1c383cb05aa0f947298e691d4e1cdc1f4850305ea332c2c98d37019e1d743cf80d516360b5458f8ebb07de0b5c7a58b0d0a7a3cdc06083530552142c2a4854f084e12ec25f84c30a7e1834073842105e610241ea85090dd21aec0f581631abe1ffc3e2838e89d313a41d443e5961a017c26f836f007e17740838079064e0aac17981e9097e05241eb83d5069a1e621c7c3950ecd09fe58f8b1b04fe21b4103427f9996164c06a80d91b0e067458f8b1b07960eac0ca87371ca60b5c7a58b1d1ede3b944068ea71e6e2c546ce879f0ed60f9c1f28ebb16320fa469b80f5019e36441ca8da70dee0bd473487670ffe0f7c35d851d05a607e40cc84e31ece1dec10d8571071e0cdc761872f04fe3aba276c0cf1a6d13a602381008947147410d85c8893f3cfc24f41db8a1215c435d81da88f70b4c7b384a303910ce658783390d1a11ec32244e588c61722251c4e30331127e79b84550b42138c0cc81c906170c2c23fc2d708c5101e79f84548783101c0b541e39d9e3b440f283c10772078a109c2130a3d11f61098f5688c718d428f44558c6a3d5a226cec91dbd0f7e763850e871f3b1c76f42eb87be13d2172c3df09e5002e00584f285a73e7427441e19f3a13b20cccf9d071d05de0cc833f033e355415686a51b220f743ee87670ffe3b1c76e821b0c6a3d546d3874f1cb639c43eb8eaf1d863b640bb8f3f1ea23da41d382eb001613cc27d86f705ea142435d8521061607841698fc682bf1dd417240ed82be03b205cc44d02cd019e238842700ce118205ac0b901690dd63bb8374807b00f458a4265819e0992151c2a30dc9104e4718b14880f226c58743ed91922c4209fc3ed027d082e1058b1481970f6c0654011801a004206fc0df16310f6e1d18708864b0c945874307949e203418343bf87b206ca060c4df0181063e0c787da8777139c37541f783ee137c405814308c10e6e17a850c845b101c2f3403d813a00f411642a58e520f6a0f3c54f054a104a06acb1d073603540f343b3962a05343be41e78dba2c3c524885f0e361c5451c87d9139e274445a87f508c5035606a86d1161d035606a8b0c832f132c2f3816481ab03540cb87c9161e292442f81911632017c58a82a1029a137c0e6858303ce1c4c4464197963a18cc40784530caa11fa06acb1d161e2c3458c805f0da2203423f876b09be03543198681108a1954392888b08a5035658e8b0f101a1b4423f876b0d022114369864f06b2035439987a3032d0e7e31d86750cf50e6e58c807481db03b458a4395962a36741f3884c86eb18ac2a34357933a149a187c55109c90c3613088e481eb332c40f863301ea3532183c9a70d310bf66c3867885d31d3c1cf87ef059b098411e4231846208ca13fc8bd0b2d09de17e875084c333743378cda84bb086c37c857084b7276451841f58da22934440405380a60752058c6dd105100666da80b11b65) (ReplayFast.packedGroup 6 0x21443ee86f71cd21d9c42985091dca3cdc35d8b15161e103c03a81591036207c6a68787036e09e203acf371ca63b942b98f6f1cb6165c13b8571043601d479f85f71d863abc75280890379024e119889f0825020e4cd881d0d3101b65868b0f005a00442b98b1d030a011458a8b19030205f404788ff0ad215bc05f88811492130c06a855901de02e4305899d0b5e0fc4051877f09160f64199852b05b21cd417983e1146223842708a6b1112020c240809300d903565868b0f002215cc0c2802d110229242618b1d008a2c6458a8637030205f404788ff0ade035402f80bf0172011c0458107021203e41ec83e10556231c33e883505960b6c267821700e103e60478b1d11fe16ba077c2430112146a05ccb0d161e00442b98185005a2204524808f16322c7404a8045148629342618b150c6e06040be88ff0ad215bc02f80bf12c616bc1ec828507c2188c00380b881a30f3c171823309fe01c205cc2ab118e19f416582db079e01c429a836a812b293c4508882808b00b458780a5163a011434086ea808b2c3458780450986293c01680a5030a023c0088b1d11fe15cc58c80bf0d0216bc07783f107b2276405c82f314620b6406e80d711120ca419a8326808b004458e802d161e02940c2857311021a043754011811e007c58c8b1d161a02fc14d802d00be2c3c00880d116320fa400f80111b96332c5868d37019e164c3ae80bf0536361c2c387dd1b22023c58e88ff0b7e0f8c75d805f161e060c0be8f6f1dca03e458a8d9f0a32369c0228a49149e3cdc72986f71cd21d9c42985090d7602ec2cb86f90ae2086c04a40d18582034458a40bb820a1f2404840459996007c5868d37019e361c6c880f91b3e369c58a8519163200440be8ee503063dbc0c283e91b96164c3ae85870fba2c742df808f07c63aec01688810f92228473484fd1ca61d9c42985090176023c58c8b0d017e0a6c58e8185030600b458780f9162a081c28988ff0d2627143578a3905de299c021804481773cdc35d81050b2e1be42b8821b012b02540c980ba820b1d3c3f180e581ca038c19540f996322c340088b1d011e00b402f8b0f01a3029447f801f161a0a6c05f86810dd6024407786fd04d90256044883881172c3414d82f30d6e0f643f34045940628140234043961e0ed440a829d084100b600f8b190022137c06a8b0d00be0a6c05f804316ea15bc2b4802d003e010c77285731ede15a42b7808f07c63aec58c83e9161a2c746e58ccb1a6e033c2c9875d1b0e161c3ee84931b22137c06a829b017e0fbc07c8f37012a03e40218ebb1b0e3cdc00f8ee5011e0f8c58c83e91b96332c5868d37019e164c3ae85870fba124c6c8801102fa011441e835f1cd215d442985090d7606141f785731ede15a42b78b7501aa2c3c05f802f0436206c2b880df0df23a942cb853d05aa090c0de80c30d2e022c1ec8292812b0a2c137855d07a620f41af8e690aea214c28486bb005e086c2b886f901a2165a016cb15076617b40a68637045a154c265802d0bde07dc230836f007e01e413780950b3903e6047842b161d01161f784df072620ec0224043803e2c3405f8b1901f2079c04783e31d760fa40088dcb199634dc06785930eba361c2c387dd0926364426f80d505360fbc02185571dca09cc1388f6f02fa0a0413d855d07a620f41af8e690aea214c284810508562c3a082cf370d7603d40178ea50436037c2b840f9962a0ecc103822d0441010e1f78b0d03ce004426f80d500be0a6c05f836300860b84161810706de00fc2888079068211740f6846d03821604137404387de2c340f3801109be035414d80bf06c60b8416185110a0a03041a0845d020a11b423586b70b02010c13781c10566157437487a681eb14f4121836081df028c1f886c4805b05342a983d308ca00b202cceb100b103b63e787b281ab2c3405f83d502160bca068c8a1161a02fc06d80d107b20bca068c4d30b5e1b0433a409181b60efc2d7404792b61da41ec8046811f007c5868b1900be2c6c16a83cb161e0a6c05f84df011e0b2413780910d5a22940a484f90d8e075c29f87470842191435484c30f120d1a05dcf37093d01d679b8162803f007c58c8074808b02ec0cb402b8ada00ba00fcb1900562c74586801f020a064417983d90c6608ea017cf371e960b5c272401f963e2c3458e802b01aa2c3c4068b1900be007c12f802f054203441ec80f9013e02740da80ed0f92260c45988b512fe011437582070ebe0ccc0b886870d96064417980110c12231c0a781090216043433e864905961eb411385510a961ba403881d906da085a076cb1d005623fc3cb40d1963a18cc11d802a8137165c0684045916a22cc27386c4805f007c5868b1900be2c3c58e802b162a1dac2738adf014a06441dd81f5116e290c01783d9136226dc2bc8577013e126424d80ed104a0a141da849113f627e4381402f91fe05441a2863b0d4218a405c887f124e0c4a00fcb19161a2c7401588ff0ff2137c01782a7107622740a6855307a605a4126854108da007c1ec8623032100be58c80d5163a1fe416b8f4b161a332c2c98d37019e1d74587880d1ede3cdc58a8d9d0f3e1dac1f380f503223aec7348ee5005e394c39b83e90a0601141ec82f3110a041c084810b05be03041a985990a92153c3e286e9072a369c3bc87671b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x63c2818ebb0fba0bd43b385090ffe15c410d821f03be3b0c7578597003234da03acb1f004a2c6400e801b19963b942b98f6f07d239a465b84ef1b0e2c5410382971b96154c6cf8ea51e963cdc16b83ef032e0ecc0a6814309be08b402f80c10bde3aec3f781d7161e34dc278818f019612bc3a386c710921f743dc80d50a0601d20cbcb1f1e6e2c6c0128b19003a006c6658ee50ae63dbc1f48e691b0e0f8c6e58ea509de352c06e80d71b2221243ee82770a06037c17a850d0d7600bc10d8ebb0ae1028e40d899d05b5007658a8297162218842d483b302fa065a00dcb1b163a267447f801b157a2c3c40d86c714920b6a00dcb1b19962c744ce88ff1dca2c642778d8702e6067430583e3162a2c7c01282071b96154c6cf8ea51e6e0fbc41d824b015e16cc0aa85f500361f7475d8205161e34dc40d86c70b460b6c06a84c30032165c7578e53163e0fbc16b8b1907d239a47a58cb709ba3b0c7b785f7003a0c142ab8f3f09d6180c6a580a2847319ac23a40578be61802024c049163500960128b18809326a4468826e804b2c7c58a855316362c3c4088b1d0c6623fc4ce8025029a0a843cb857b116a081c12087c9106217b4410809f00ae2c4c1ba823906ae1d7c20d84a8804b2c3c58886c316362c744ce88ff0c66204458f8b150aa60a5c103823b048211644d889b70f9215ec45a8b130c1621dc3af80e10322012401282e107de20ec1a9811f084e224c29f84c308420b6c0418ab505b90b865878b1b14922af416d42779b3e369c13b8b148577206c15d42db9636182c0db878704f90b362f5813e849f0cf435b41a1962a0a5c58886210b52137c02f814d02fa06841278164831f13bc42884ec8037367c58a88c5031e006c3014277961e103413b42b5961e206c15a42c396322c4444282e100be0a6c2e080d10d7e0b0c011c02303650a1e1438b10831f367c65b84ef10a22314166818e858b2c440f7805285872c4414d86eb0b820fb40bb42c18b6214c215dc7430b6e1a0a15ac6d50da50ace40d85bb1346080a030cf371e963a9c7578060816b16ec52780b4854f18142f242a5855a099214ec1d3095d087605e83590cb5078e30c81c11d5e078a07bcb110542087407b428b9996367c65b82ad1b0e0fec58a830d06750a1e2f7862084f7182c3c04277996e0ba40ae427387b6369a0f6c18503d907462fb889503a1089e58d83b5044d09c614d85ef04d509be58d83ef0aa60a1c3e04261962a18443e88694846f2b7c355882b0f950836106802e844f1ebc23c42178b562c3a101c5ff058907de58784d3149e1bb20f6c419161d07664d188a103b2114a0f1c5711d86086c10f81df8bee1a1429082d303f2066427182d71ecd076631686bc83a313043f941cf8c7a11320e0cebb07bd001e18880070b1106f614e83b4835f293c4584143962a053414a8553104103960a180e4835311ac25d844683432c64170830303bd0136155804c8327223458c416986a611a40b4417796322c3402f88850082217208bcf5d1ebe0e242438485022a045a072c8750399025658e88a10c2e02542d7862d122a0dda067c5bd10f502ae2b981768033033c6c88cb71b4e1d3c3dc801901c902060558081080505de1fb855682e70674172416389620c1416883690661009658680250575056e363809482a33d2c79b8eb11d86113410d877b1ece0fd42cd8f3f0bee22b44474149822620dc0b4412f846605cc2d14113961a044c37841278d8e20643a08324822f045c594410d86420c8c21241059a962c445878d37081a184a07cc1cf073903c67a0847c81df1fbc130840881cb073c25740dd89de12aa06bc8070bd1014e14d805281ab2c3c40d83248023004458f40d18536229205dca4f0eca0d9205cc539091d028e0d78176813729243f240939a6e0e8a048cf6f09c5023e0978378811708dc118407585ea01b672986190135019629e8816808b060c0c288808087246c436402d874e0784032401f824605aa008c01f1b96332c5868d37019e164c3ae829b017e010c1378d870b0e1f742498d91011e004458e88ff1dca0f8c75d802d1632017c1f48045162a367c31b8da700da1f244508e6909fa394c3b388530a1201d458a8573161e29244e288970c4101d679b80bb0d7601d4007823301c901b658c801f161a0a6c05f804304de023c58e88ff00be0242022cb1d005a2c3c05280450d021baa022c01f161a0a6c05f804304de2c7404788ff1632017c0484043961a2c3c01680110ae62c740c28095030205f404788ff0ad215bc58c829b017e011458a863700da1f24045855915b22b240498ad90ab22c3c5868693157a29244e2808305de010c07780d4812702e417986b707b2027c04e8291118e257c05182cb0ace130c00383cf06d608cc29a823709060ad2045c08f005a004458e806d0f922c640228b150c6e2c345878573030a02540c0817d11fe017c14d80bf01a21f2458c8b150c6e023c0088b1d11fe15a42b9802d161a017c58780bf0d2629244e28a3905de0d5453380830086011c045886f10ae0424078809281a302e435b86270116027405188c70cfa130c16580d081ab182c3bf40b996322c3458a86370ad215bc5ba810901ba035c195836906da08cc44f88a70282089a051c08f07c63aec58c83e91ca6151400f8dcb19962c3469b80cf0b26) (ReplayFast.packedGroup 6 0x228426983cd007618c433a85af07b222140bb843907da061434b40a99ca613ec281886d1a6e3aec79b8ee50ae63dbc3b38853005614240548d4d0246372c665818f107902a635d8ea7041901b60f2806103120fb2015ce691ca61d9c16b8f371e96165c03686f91d4e070401540598cb20162030c81b078610241a985b70d9d014e2de86ce802f36746d38b1507ce3a9c16b860f002e1fbc3ff80610fae39c472d87f1199612ca024cb13161e206c58f8ee5163a15cc7b78b7500323d2c65b84ef14921a4c58c8e6907d20b2402986c7081a012415d8e53010e2c542a98d3709e20ad434782bd03361d742f483370b7a1d1c17284fb0a0602b41c38517014e01dc75d8d4b03a60ab403e876710a6142405780a90c5a02cc46c8b1d157a0e5c1cc864b04f21f2439e832f10c204ba059cea70ffe15c410d821f03be3b0c757859719960172057cb1907d239a458f857300a6012472984ef09e21d741728b13163a2c3c04385e909f6140c2068d3700320b2458a869314921b1c0cd8747015a0e1c0538d4b055a01f43b388531d762dd42a9851700ee206c15e85bd05761a3c19b8ee51ede3d2c03c87c903fa016c064865104ce372c0ac859703c63a9c1cb83990e3a1fea056cb1f0ae6014c5898b1d161e021c58a801916ea21b2053c4df029a17bc3ac4079903601e43ec40878d8e292440d80bd0d02212c37580798d7a18c42d8864d0e2e1a0a029c019163e2c641648b0f196e353469b82ad00f20e1c14380531996099203ccb13163e00645ba82b5163a2c6400e868106b2353469b82ad1622017c26f829b05922c3c3498a4900f234dc65b8ccb04c901e60298621029a0a1c0c282630b820734046819b0f9207bc072819280a72c7c5898573163a2c3c58c801d16220a6c02f8681056a0d640578dcb107a2c641f48e69163e2c4c2b98b1d161e0074588829b00be1a0415a8359015e372c27780930f6a140c02982b5163a1a041ac86931492206c2b988230c162af447f80a7015a1db436682990b6a1e840cd8a390f561f4c3e687a90ab6055c142813880a73a9c17a875d11ae1f7402982b516322c4402f829b163a07b445084d3079a0fb401186750b5d014e7298ebb0d26292440d8ee51ede3d2c0598b1907d239a458f8b130ae62c74587801d16220a6c02f8681056a0d640578dcb09de353404987b50a061d7446b87dd0aea214c6ce8ebb0d26292440d860f0fde014c58f8b1d0d0234dc58c83e90ae63dbc7a583e3014e142426985970df2021a029cea700a607b416286fe80a72c641b78b111d76017c26f8b1f003215a42b78ee50ae63dbc5898f4b1ca6165c0f185d301d2009459480cd022a014c03c81850b7a22a2059c59703c62c440f2840907da061407340af84ce1dac3c58785098a1baa02cc6f900b1029e58e86eb11fe16bc1f8816710b6200c05340879dca32dc1f185711996086c427821f0ac6077a024cb1d007618c4024402b8d760f8c0154049963a291c0ec403b963a268c34f402396220f640118176805b18c40d24019996e13bc69b83a30eba0b945898b0f103600641f38b1b0c1604441f18ebb1cd23a947a58b1d1dca267447f8ccb0076372c00f8f3705ae01245888d4b081a0ab40c783dd0fba081427e82f50a121aec28e8d8706321d3c06f857104361dec7b3802d0b363cfc2fb8ec31d5e165c2e680b30a8603e2024cb1f00322c4c58e801f07de0b5c79b803b1b962c6c66588ff133a3b942778d3707461d7458783e702220f8c75d8b1907d239a47528f4b0aae3dbc0578d4d1b0e161c24980490fba140c0ff808680932c3c36382d710362c6c1f18ea51b22161c24987dd0a060bd40ed87ff01be1d9c41e8e530a860122057cb1f07de0b5c27783a30eba0b9458d860b07c62c641f48e691d4a3d2c156818f07ba1f7410284fd05ea076c3ff80df0ece1d3c41e8e53113a02cc6c385d70631007e3408b1b11fe2674587881b0c162af415a8a49024a0c541ac80af0ede059c2da801e80772c6c58e88ff133a00645898b0f1036182c0888b19163e1dac0d48797016e0d5c319819102e21f2458885bd0b6e090443b870b0e6a1b8443d811f06c600ec1b0408781be021a092cb1b157a1d32088cb1b07c63aec58c83e91cd200647528b1f196e13bc2b98f6f163a3b9447f8ccb16260f9c3408111016e372c0e58f37161e34dc27886c710361d746c38d910b0e124c3ee850305ea142435d802f043615c43ff80df0ece1d3c41e8e53019620ec09281d283972c7458d80c10fda0fc4333411196362c4c58f8b1d11fe182c665899d1dca15cc7b783e31d762c641f48e691d4a13bc5888d4d09be017c049875d05ca044479b8b0f1a6e206c0c783dd0246372c3ee820509fa0bd428486bb005e086c2b880df0ffe20f43b3822d04aa394c1438263030a16ec09281cb05fd048e588829b1632017c26f8b1d11fe26740c882670c661e5c1f6824108ce1f2446a80410101044658d801916262c7447f86810c16267455e80c1161e0ad440d8a490d261dbc1ac81670b6a1e84091811083531b2458e419780422c420c7ccb70549030658d8abd1212157a03ac4cd004b0dfc0d4401b8962094c26a401996262c7c0128b19003a0fa473484ef1b0e05cc58d83e31b96367c7528f4b003615cc7b78b1d1dca332c47f8075157a0dec18a8e530ee6)) (q (ReplayFast.packedGroup 6 0x3a43c6402b80ca2c7a012c6a1073d008e0b18350803703b45894019824e2c3a00bca4d0105004e58786c70c9a16c43958711092a14fc398400994de0022006c019163e005c1f780250036004c1048019002e003475d8b1f07de0b5c16a853d16263cdc7a58cb709de0f9c58786c710361744108820f163a36746c380b705d606746e5879f0fba081458c8e6909fa0fa416482cd05560d8c69b84f11dca3dbc0ff857510a6008c0ed80df0df23a9c2cb85cd01da1a5c25b8ccb08e20a72012cb150ba1008e589881b0d8e3b3c768806112ea25bc001836f006a05ac05a81b709860cb200dc019002e2c7c1f7802509de2c44049875d05ca004c00c8017001a3aec58f83ef05ae0b5429e8b131e6e3d2c1f382b702560814587881b0ba20844107829b1b3a361c00d8f6f163239a427e83e90592137c02f82ab06c61afc2f781ad00de0754772804f0892064c03685bd0d6200ac3688dcb03fe15d401188530fc21be40ed402b84222c6416485ef00be083c35f83630556112477281e709be0fa473483ef00363dbc75d82d705aa14f479b86cf087e221438783d5063e0c7418d8e530e961d9c354885303d6076c2c786f9048e07fc2cb4025962a1742011ccb71cba12dc66584d88027006400b800d1d762c7c1f782d705aa14f45898f371e9613bc1b086ef070e0e1458a8d9d163a3b941f38013016e372c01c82711a9603743ae88d70f6a1f7458c83e9059a2c3c69b8f6f0d8e103440d82ad0f8a20f41af8e690aea214c6c38105096e173437c81c103b61aec7678ed100c214744b78975000605440b580b50cb1004e00c8b1f001a0fbc00b853d06c20e141c382f105aa2c4c588829b0bde2c64009805f01a20644587880f0f0a21ec368843b00a5003600b8019163e003458a83ef0ba1003658f801916322c741648b0f149200341048211041e0d8c589816d00b61a0440d82a700461b1c0db87ed0bc208740b5400d961e2c7400686c7162602f434082b50d2619d43f68501043a1d143a085a30c0a1e545598ab9050a16ba011c359161e1a4c40d86bf14922c4414d84df0bde21ec14781ad0b7a053c21782990ec61d6c475400d963e006400b8b19001a2c4c58f8019002e2c645878b1105921b4438281910b7a008c1c385ef01a221ea006c00d0025008e29e836080272c4414d82c90bde09ac06886be801b003400980f4803b2694522841c802f006458f84ef16262dd42b985690ade2c3c0248017081a2c64011850b070e236469b84f10eba016414b802b003a00945898b1f16ea15cc5878049002e008c28588d900b20a5c015801d09de13c43ae8b1d016e372c3ee8d870b0d00962f487dd00fa372c47382ad04ce00946a5402b80322c7c29e8b1907de019c36382d510362c744d188a109a60acc2dd8a4f079a00ec05d85db0d2e0ae42d78813026e14fc23784e107b2233c1d8810d02920dc418b865706ce0d6c0ca860b087e012a00ec4ef002e2c7c00c80491632008c278875d05ca016469b83870a160b241f48e69161e103475d8ee5163a15cc7b7856f0ad22dd45898e530ece02a4281885300560074017801d16322c7c00b80190046016469b850b070e2c3c206856f0ad22dd41348267004a352c145402f9b9600e40ac82ad1a9617bc012c29705920fbc16a84df07a6029c1de802508da07a40188029009a2ca427c83c50829007658c83e91cd22c4c58f8b1d002e0064024802309e213bc3ae82e51ca602a4281885300b234dc29e83ef0a16019c46c8387161e10343638ebb05aa3cdc77285731ede0f9c05b8dcb00721d3c00e8cb70fde332c6c380ca803b018428486bb005e086c2b887ff1d4e0e5c00e829700322c7c58c82c907de0b5458e856f0ad22dd426f85ef07a6029c0bb827508da0f641ea807b0d6a16ba00ecd4b055a361c00e815c81531dcc27d8dcb016e17a202cccb709de005c58f801900922c6401184f10eba34dc29e83ef0a16019c1f48e69161e10343638ebb1e6e2c4c40d8ee5163a15cc7b78b151b3a02dc6e588d70f6a1f74281805909e2007202cc83d0aea214c0158a4f0a86035415c87fd03a6332c38d85091a961aec427802f0b9a0972011cb1907d239a458780170d8e00640248ebb163e0fbc16a853d1626206c7728b1d0ae63dbc5ba84ef10da0abc58a80b70d02372c278875d00fe1ed43ee8503003a20f42ba88530056268c45084d30b76293c01d80bb0bb61a5c40981370a7e10e421988cf07620dc418b8300803b361c6c840178032012458f83ef0a7a2c4c587881b163a2c4414d8b190592007402f8681002e142c1c388d900ce17bc068878504861afc155814f02da194401185bd0b5e22cc37583770ede1a1c14c8a1f083d005e6a68cb7163e00645ba8d37055a13bc049875d161e2c4c436807f002e0e546658264802f2c4c587804900322c7c29e82d507de2c640548b1f16ea0064024886d1b3a14f41f782af196e13bc6a680930eba01fc69b82ad16262c6400e83e707d239a41728ebb05ae3cdc77285731ede3d2c30787ef0f8a0e546d3820509fa005c5888b1909be0a6c58e88a109a60f3401d86310cea16bc1ec888505e6115c38040179ca61d9c42980170246372c665874f109e165c02c40a980da0fa473484ef01261d7403f82e510362dd415780a9163e006458c8b1105360fbc16a853d163a) (q (ReplayFast.packedGroup 6 0x32400d800d163a2c7c5888b0f0d8e29ac518809b095a0f241e280070dbe18b41f78b190f922c3416a853d162a22bc028836f00aa1d541968309006a02740fe405185aa01440064007963a006c0068b1f16222c3c3638ee51ca6372c27780dd10a21f74734876714d628c43e48a39149a026c25688490dee10346a580c107b226dc4d88d37055a05642ca8ebb07de0f141e48b1907d20b5429e8f37162a00344578779000e01bc1b9844106ba0142064c6d71d760394305899d11fe09ec32b86df1306204c343813b071a09e4064829115b22b2404f824e81cb3b9479b8dcb1d4e34dc03dcb1907d2394c65b84ef10a21f74734876710921bdc3ff807b0d76367c15681590b2a1ef40e78ec3043603d42fb81d101de17e2060cb1d00362c7c58a82070086190205dca1f1cd21d9c3ff807b0d761e1c19b810080a32c54103855300a21cec1a9855d05122082037c1bf00f601bc35d8ea70a3a0f8c05d40bd839e086c03d8ec30d76074405e40a184363b0c10f85f70195006e6e5800d196e13bc58d8ea50c16024c3ae82e5163a267458780171d760f8c47f80a10c5a18c4665833302460f9c05281210dd609140608e531e6e1dcc00d8d9d11ae1f7437b886516320fa477286bb020a1c0c73489b71362297c3b382270ffe05842b8883f04360394081401b801a2c6c5878b1d014218b40918121000218c419980a50dd61b7c47f801b16222c3458c805f020a1c0c1ec84e107c217bc0244123963e006c5888b0d05362c541038b1900be137c2a9814d028617b40d086fb0399047e58a8b1107660a1a050cb1d16360034587899d0582028405286810dd6192a063c3e107b20d22050cb1b161e006c58a8b1916222c3458e899d0a6216f412080a108a61f24310826302fa0f84385887a81432c6c305801b16222c744ce8b0d163e2c3c58a8b190482081c29885bd0cbe14dc15180a11636006c5888b1d133a2c3458c824108a61f24385801b162a2c6458680c7050d028613682f307c2046c08e822105960ff418182250dd20284460410f843603d207bc2d71ec5006e58d800d14d62c3c3638b1d0036029434086eb04b6048200dc00d163a2c6c58c83e9161e056c7298e691dca026c79b88ff002e26741f1881b0d8e3a946e584ef1b3e006c4ed89d9020a204c2298a1f09e20b6c4288849156a1f7428187230ece10843ff87930736361c6da86bb0a9a3aec3a781008037003458e8b1f1636006c58c8ee5161e056c5ba809b1e6e23fc00b899d07c6206c363840d199629ac3058ea51b961c0c2ea82ef095a1f244598d3709e203ac07b88130d4e0a640878e6916320fa427788490a06394c42887dd0ece1ffc1cd86bb1b3e1e3c6da8d870a9a1d3c2ca87bd0f36086c07a85f71d763b0a087c5b3038e09f443581750e7e08542de81c3065a0e2c0a1823281ef3a9458d83e3133a23fc7728e6916320fa465b84ef1092140c72988510fba1d9c3ff839b0d76182c2e38349136e089c0b0883f03e605642ca87bd0f36086c07a85f71d763b0a064c10f0bb1006e58d8b1d11fe003458f8b0f10361b1c0648209040e2c540528adf0d02006c13086eb024227642cf845102d603aa064cb1b163a23fc0068b0f01362c7c40d80c9014a1a04375812113b203b2064cee5001a2c3c58e809b1e6e2c6c4ce83e3103610346658b0d0c163a946e58cb709de2c546cf811f13b6276440980e10a6e394c58c8e691d760fa469b84f110a221243ee85030ece21943ff86bb0ae2086c07b85f71d861ef42ca815903e61fbc064411f9dca2c6c58e88ff161e005c006809b133a0f8c363840d14d6182c7528dcb196e28e45278a4316320fa469b811f16362c3c58e86c7001a29ac51c8d3716320fa47348a4f1ca6290c772809b1e6e005c1f1840d19963a946e58cb709de2b64564883f09da214442487dd0a061d9c3ff839b0d7607cc0ac85950f7a1e6c10d80f70bee3aec761411f89e203ac08f8cdd19b619cc3388669044e26dc1a4863f02761762076c00d10fe2b7c535860b05ee187c3a482d908e603b42114121801a02944ce881305821b1208fcf371cd213bc42485031ca621443ee87670ffe0e6c35d8ccb03e605642ca87bd0f36086c07b85f71d763b0a075cb1b11fe005c4ce881b0d8e182c3a185b7071a172c07584750cda047c1018687044e1bac4db845e823f16dc2e580eb0471045634985008223206c34686f5024205aa080c595020103b629580ed07de043621e842c820b16bc4008466820703d43a787be82031ef42b88ec3043617dc07ac40708fe020c07a81f881ef3cdc07b40f9933a2c7207bc40708fe020c0e480f583320b5c04840bd88c6101c05e40ed87de092a074cb15040e0a5441840c9847a0bf2037c1bf0f7a01bc0e780c881cf3a9c3de400d801a2c3200ecab900390396276810281a33d8c057406f9d7601ba064c6bb04360322065c6850a42020c0fc819905ae024205dc5710106086c05d81f881931dec23180bd815a024408040bb8ef602440cc408187b2020205acb1102fa0342059cf6903c102be7b483a6815b3d9c0f040919ece0242054cf3f098d020e7b782d280f7214c1ef406f8a0e0f7a036c2f507bd019e429850880cb141c284405990a61432029c7c507b9013e1d28eb0809b1f5c758404b8ed608da024c0f7161900c60a48b0c805f) (ReplayFast.packedGroup 6 0x34dc1d18851055a2c3c206807d1996003c753801d00ea0b540038b1d0da22c641f48ee5001a097c7298f370c66203c66e866104ae01741a38201036e3aec05d4027910216bc518801307de1f5452183d9066601c41f98ebb0bfe105c02c857110ce1aec10d806301ea0e2c2fb81d31d8601743e34005801a2c445358b0d0da2203c3c8829f03222c7c58a8633040e114c46186eb07b205bc2ff84170bf61974070809f10ce03f4031805b023604741c5867d02d60014018807100d612ec25f852c801f003458e8b1f003a01d429e82d5000e2c3c368880f0f220a7c0c88b15163218cc103825f06ae267447f887704761e5c00b85b70b6215ec2e3813507b22c343e4811300ae05c44ed84450f620bbc13c8b11004e01ec39a800f07fa0b8c3124057961a23fc14f86d1162a18cc00686eb00ae05bc2fd809f10ce1cd407e80630356016c08d811d071619f40b588af000a00c4038806b0a961ba203ac007161e1b444078b1d0f22064458c8633001a2c6c3058357133a23fc43b823b002e16dc2d8857b0b8e04d41ec89b7044e297c1778a4313b60ccc02b85fb013e219c39a806316220e2c3a2815302f205aa02ac00d000e1b4458e86eb1102290c0fa8633101e2c6c3058357133a23fc43b81310b620f644db89b10232089c588867111a900ae3d88118803b001c58e800d138a007434084290dd61e2c587401d800e203c58e801d001a271458f8633162a2c3458782b1056a1b4404d82ef058e1e2c5248693022a064414b82070e0a2c4458c84e114ce06ac3e488b30b7a00543af86e10f2204cc02a853d048600ac588801504860b541038297001a1a2c0af814f0492099c0e681a70c3a0c3c3b0822f0822152c460402b8cea1bac2e3816f0bfe105c595867d0056219c0bd88af04ce15a40534055800e203c58e801d001a27143198b1b0c16267447f8877157a08ec1a58479026a26dc1fc83b4809f18cc2ff8919082d011e0df8e530cb2013c05e40459b0e05ca01bc00d066603b40b3401b8b662302003cb1d00aa245445985af001a2c3403a8b110536028402a800100362c7c00383870bde178c1ec845b1111001e00d8b1d161a001c0068adf163e01d404a80a100aa000448a88b31a6e2c3c5f9861f10fe2c6477283e91cd206ac5338a5f0a7a3cdc65b84ef1a9a024c3ae8b1105361a046e580470ade15a42d783d9199602340c2804504c617bc0fb8a4d008206cc39a83e1006e394c75d8117013e36743cf87b512aa1f74281892b075e1d9c75381610b9e1ffc41f8833109e165425c87bd017902360068915116616bc1ec888916220a6c22d85e2808f006c58e8b0d000e003456f8b1f00ea02540508055000224544598bf30c3e21fc58c853d05aa2c442d783d9016a05f40c080450bde1afc1b184c3011a011c39a809f006e25541d583ad07720f240f382930e7502d60068915116616bc1ec888916220a6c22d85e280ab2c740068b1f00362c3458c8075000e1a0458786c502da015405a824280ab006c58e800d163e025458780070d020294375837705aa22042618054814f0f540f840479256011a050cb1d001a001c3408b0f014a1bac05089d90e05028658e80070d02003400d8b0d163e01d404a8b0f014a1bac40d83ef0a7a0b54588829b06ee1b140b685b1005a1b3c031843d088610dc0d6817d048603fa04acb0d00ea2c7400680070d022c3c15a80a50cea00345878a49014a271437585af07b20b0a045cee508a600ec4ce8e531d4e165406f87bd0ae20282040c21f019501d60038b1d001a2c7c340801b00ea102c4ed89c513b20ccc37581a310262c6416a853d161e206c2d8864d0d9e018c0394075800e2c740068a6b0d022c3c05286c70dd628c2039c00d088210f421b80ff11b216bc1ec888680d318c416040558a7a0fbc39d843d01fd00a6231840700a9001e0068b15000e0a540148b1d163e22845868b0f149e0acc04a815b079a06bc02283d9163213840d58069008203ec3c18015006b0aac040402980362c7c58c8b0d00ce2c34587801b05aa003458f80351dca15a42b78b1907d22c541038e53000e0a546cf8dcb196e13bc20686c701363cdc6658ebb09be154c0a6814307de21b416485ed0766029c0458d3709e201cc73488511092061c0b487dd0fde01d4014876704e607cc066805102b21aec2ca81bf0ae2086c07a85f71d861ef47538397064e0cbc04ec7c90fa9022e58a82330282022c115400f870a0e1c2f7839700be0b5429884530b7a1f2419786510466003c121407b8a62031c06740678592047a01acb15163e081c01a801a80cb147410d8064802b0a540be8147078e0052032c77b00ab020c048819903f1014603280670b2a0df41c082350e9d001e0068b11161e2c740ad8006806b0fbc3774007801a2c445878b1d0136001c75d89d913b6204c6658b0d081a03746a580351b9632dc27780dd10a21f747298b11161e10346a58d37055a05644048b1d162a003458f809b000e2c641f48ee51d76332c58688490dee3cdc40d86c71b3e287c0db87871cd201ec19b85951d4e019c0df86bb0ae2086c07a85f71d86154c4ff8a01009a215432c809f0742104c0e9403588a626740724007962a2c3414b8ccb00362c440068b0f163a026c16a881b0d8e103453580dd1a9628e451882ef095a29343e488b31632)))) (q (q (ReplayFast.packedGroup 6 0x445888b0f16362c7401f8abd0d8e292400f403f807e2c3a020c7710ea60934016403f8082004401f8dcb19960152020cebb163600fc752801b00223cdc6e58b191cd20fa41f18b15163e3b945888b0d199618dc05f85930a76005442485e90a061f7443280df0d7615c410d80f50bee3b0c3de85951ca6154c02040579d8617dc7618f3700da113435d810e80ab367c58a8d4b161e34dc010881f010900c6772850301be01b42b88030807f2c3c01f8b0c8083015458e403f802200fc58e801b010e2c4201fcb1900360044020803f05ae2c7c2a98f4b1e6e2c6c1f180bf07d22c447528dcb1dca2c7466586370a7600540058ebb1cd201fc3ee81b109fa219435d851d010607e40cc80910ef6086c2b887ff0ece394c02ac8a10186236c024403f9636006c008803f162101066ce8b1b003600445888b1907d20f9c6e58ccb1cd2164c29d80150f6a1e7c28187dd007e3d2c020874f1b0e1532020cb1b1cd20b5c79b83e31d4a3b9406f839b0d76147404181f9033202443bd821b1d7615c201fca6b006f2c7405286810dd6112c58e8681133a204c45d40318d76019200dcb1f0802006c0138b18805b00fc1b7879c804f0c14258802c80372c3c58d8b1f00622c6400d8b15040e15cc1128553094e14e41258b1d163623fc58684b1060a2c7405f84050a5e0dac1e782d9047d007e58d88ff0145006e01b801116222c6418284b10062394c2a283e91cd2140c1f3840d163a2c6c47f83e31d4a372c7728d4b1b0e0cfc75d8865161a332c29d85871a6e1f7401a876700261ffc2ca85710f7a086c10f8ec30bee0b5c109801f163e15cc05f8b1b1b9612dc1fd8d9d133a08942a984050a3214bc125828101c6006a00fc659097a0864078801f004d00de58f801116222c640188e530a8a0fa4734850307ce103458d83e31d4a372c7728b1d1a96081c6ce8d871996164c29d80411d7604ac30c859510ca15c43de821b043e3b0c2fb82d71a6e084c01a83fb096e196425e821901e2007c0134031963a228458c830500622c6c258802c80632c7c1fb8b1d133215cc0088b1100aa23fc062845f161a15ac14b8b0f006e1b8c0c6818b02fe18740fd8a4f006210c417c8ab50e45015658e88ff0962015458c8305005b2c7c1fb8573005a171202acb1d13322c6458784591cd20fa475280111b3a2c541f38ccb0082372c7728b11081a0f8c75d805705ae361c6a58d37103e005429d88d70fba037c2b885750b261ed41af80590436087c7a5851d162a0f9c6ce8b1107f612dc3e187bd1d8617dc34280ad03f2066402a80d080af2c5458e8489014a204a02ac58b042e3cda024c6c7149e0fbc2aa8a3509c20116344886880772c74409803a8083372c3a78020806f0a5c103856b0a2606242d240359996207a013cf37004d00c60ee8b0e805b2c7c0c6818b048606ec04b40218a76352c5888b0f1a6e103440f87b6803b232c45c845e801b11c423982ed0ff90016002800d0ae62c7a006cb1f005a2c4c0028021001a2c640558b11163a1a041fb82d50a7a12c4164813f059a2c3c466818d03160e1c05286e70a660074086402d962a008400283f7040e14f4016818d0316090c2d3402d800a04fc58c4021963e00142b98021030611dc58c4021962200142b98b1b1626003458c80f9161e206c3638b1d11fe0084170802d1626001458d80f907ee15cc01882070aa6092a018cb13161e2c6c58e801711fe2c44363881b001a29ac30580050efe055416d89631486288c075845f04fa0444142808f037100b658a8681014a04843758001006e233409f4027815202cc0fc819901ee02ba010c99d00d100765248a6b0dd60afa005c807001500564318806800b0014589401391be22aa007c571039e0f8c073400784360202002c00d000e2c743198b1f000a02dc3b58adf0d022c440078b0f0da202940c888bf116e07d4586848d0042290c58c802d00aa017c36283330cea06a4229867f0b8e000443f8a3109920f6414280f309c2219c3b48973038a0e1c2f780490e0d003e340800d116a22cc3628b0e800b001c00287750eee2c7c5878b1900aa2c34033800f001a2c7458f8b0f1632001c00287750eee015429e82d50dd61b444078a6b02321cc42d8802d0a7e1c6424a400f800e2c740068b1f003a2c3c00287750eee2c6402a86eb0da22204261853d05aa2c441f78119085a00b40318072800b001c587800d000a276c3d88b19161a2c7c0338074800b2c7458f80750a7a0b540038b0f0da2203c3c88633000a246433a86eb0026065c0164005961a001c58786d1101e2c743c8829f03222c5458c800d163e0014010805f001e2c7400380050c662c7c37585ff082e027c074400f8b5e00b41ec83e111aa219c020804f0232059c1998001146217bc270801510e200d2002cb1907d232dc2778d3707462144022800d163a001c587825f1ca613ec734850319962c340078ea7163e007403a853d05aa1b44407879103223b9479b86331622352c535840d100a20bc156807d0ece1ffc00289a5004e2c74003801d161e2c6403a82d5001a2c7c29e8005134a1324368880f0f222c444178633100a352c1f484ef1a6e0e8c428804504be394c27d8e690a06171c14f81910dd625fc2ff84170bf6027c35b80310c8e19bc39f859102d62b2443c896d12b500c63e48cb709de) (q (ReplayFast.packedGroup 5 0x2c6c58e87971446007a007c0111622001c361882b001a2c6c58e88ff14d6125c1a1857d00c609e456f804b161a1c7c43c829707b2210a006cb150022001c58880b71639002e1e884bf0ad202e2004c82b0ed6148c31c863b014a0462003c00900222c44587800d163a006c58c8b1f007e004c1648a490d8e2c541e58b0d0c6e022400382830e8e036c016800a800f00340088b11163a006c5878e691b9600246a58d37033e103409688070bd21f7466580550aea207c6cf8021162a2c6458683e91092140c52486930d8e2c7c009803f1e960f2c77285190ade15a475d881b042e22a408a87870d1e136c72986430e8e0cdc2ca8051011606fc00787c9000e0b3c2fb80411d86013432c8663096d004e00d80111622003404d8b0e801b2c7c0048b15040e00fc0068ebb163a010c16b855300222c4401c8f4b1b96352c00d8d37033e2c3c206812d100e17a43ee88491e6e3b94665805506be004c729880916320fa403785951cd1005613f889280272c3414b801116222c3c3638b1d1142293c58c86370092041c311802d07b21d1c00e8430801b2c7c00d803f07960b540088b1100122c5458786c716322c7402c800d1b96352c69b819f081a04b440385e90fba212472986f707d214f479b8d9f1dca332c31b8055103e3aec24388091cd2165402383ef0552206c2618787047a12dc6c383fa801b177404e827e80132c3c004801b163a00440438b108017154c1f7835310760114317823309c20aac0b282b90bbd00265878011199614ec00b8ea7007e006c6e58d4b1622103475d8b191a6e207c0068b1d014a002434086ea801300446658b111b96352c29d840d1a6e207c0048d870025002658f8011003600fc00b8ea719962c4458e8b191cd2372c6a5853b0016103400a8d37103e014c3ee81b109fa0fbc1f48ebb0d8e002429e82d51e6e0f9c77280df00da1aec00c84b7005215bc2b4815b1102394c52186db149a16540178036801b00346c38012801b2c7c1f782d71e96352c665853b00162c4420680151a6e207c02987dd036239a41f486c70a7a0b5479b8031001a000c03040378f7a015a014cb1f07de17446ce8d8707f5006616b8e690d8e3cdc58f87c30f7a003c761821b005217dc0e8800d0aca1962006c3ef0d8e003419b877905da130c09440179b9600446a58d37033e2c44587840d025a002c403801b006a014c3ee81b1163a002479b8ee516320fa400b801100362c3c5888a6b006d005e7a582d71d7639a427e868100b62c7447f8b0f002e1b1c06180d50032134c01d81f713621d140de87af026e1c9a02dce530ece01bc2ca8d87002501664508554807f) (ReplayFast.packedGroup 4 0x1f244508b190c6e20ec119800909c228940c9870f0d9615fc001862305ce0e0c13c84d680132c6c1f18e69000e1cdc58c83e90a063a940008ebb10ca394c16b800b101a0044588840d0012332c29d8f4b1dca352c0078f370d76147404181f9033202443bd821b0ae21ffc3b38017000e18cc58e40178162035c03e80351a6d004e0038b1b163a23fc3cb400f93a20b1a005cb1f07de00445888007163600340008b1f0016203458e88ff161a0a5c05f8553040e003c00386331639003e0588b1900ee18dc1198797116a22cc375875f036a14a404f82290d6e041c0858109049a01141f582df05a20262004cb1b0022003458f8b11161e001c2008207163a15cc47f85530496004a000cb0f0022001c58d8b1100022c7447f84a1003200445888b1d000e00040078009001a2c3414b8b1b163218dc0c88b1f0aa6081c0b78777036a14a404f8391076e1adc20982230556005a00cc1190dd60fc200bc1070325003e31d86390d4200aa000c0111622001c58d800d163e10041038b1d0ae623fc5868b0f002e0a5c2a984a7051a002c0078535163204fc31b8019080a0c142588297163a004458886a10f62009431482d900020f3c16682310079006600c814508e2094430d872080330c1425887390e1a008a00bcb1d0b5a1a843ef40138dba))) (q (ReplayFast.packedGroup 2 0x1b7458e8b1f05920f2c16a853d07de002410380890c6e154c2e8886d04ce2c3c019880d02ca052c252813d0a7e02dc12c809f0c6603640278585002a1954069400980222c440038b1d016e2c52001c001004e2c62000cb0f000e002c3ba8b1b163a23fc0068b0d052e02fc0008b1f0aa6081c0088b110026) (q (ReplayFast.packedGroup 1 0x2c4400386dd163a0b24524800d04ce00cc0b2820b013e013c0fe8078801b2c7c1f785d08017001c58e8011016e2c42004c0111622001c0008b0d1632) (ReplayFast.packedGroup 0 0xb13000a2c3c58680011632002c58a8b1f01120a5c00480030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040800008040000000000060000000000000a0044020000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040800008040000000000060000000000000a0044020000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040800008040000000000060000000000000a0044020000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 77, 86, 90, 101, 103, 157, 158, 206, 215, 235, 242, 250] 0x4040800008040000000000060000000000000a0044020000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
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

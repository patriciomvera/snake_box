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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6658c831317060d8218ac8a114690c4e1b28b18813f027c30a8b1486230a6c13a40a1962a1854050430f860e0c0c0cc430d884a10b4042846f033905ce4a8817312ad0c2e0d2877d0d0e1a02184c14d08b90bfe3be82fd955a2a5217dc7570eba0baa17cc1a50d0e1b34340426f84ea2dd413742f792b22f6c4ab42f5839e2c42179c815103a2caa178c9dd13be066a177c9b1136e2caa175c96105d50bb60bb893705d725940cf42e9962a154c172c09d04450b76588873d17761cda16bc105020e0672167c901120a066a163cb15045a2d8411442c5813a2b5458a4177963624cc0bb893685830e1c1c28198857f0f6458e82bd91fe262a15dc36906de067215ccfd91fd1084e1098e16856f084c70a42b58426384a158c2131c210abe1098e0e836b06d469342ad836a3492155c1b51a450a9e0da8d20853306d468f415182a23462148c1511a2d0a260a88d14850f0544689428582a234420dec1bd19f509fe0de8cf884fb06f467b4279837a33d212dc1bd19e509660058cea84ab077c64e425383be326a128c1df1931093e0ef8c96849706fc63d41d183a231aa123c1d118d107660ec8c5c83c3076462d41bb989a07840dd8c3e848b078461d424396161752120cb0b0ba108ee58585ce846f2c1c2e040a196120282024cb05009108c64cf8b1c844b1a8439d421f8e7e1a34382421b8346180c48685f8842f03ec58642139c160004706420199fa1a5467f41ff83962c420fecb0d01ee00ac07e41fb94d62c440fcc05f163107de4f089e3033507d658787070e0a23342de832680770ca401d833083b72c3c3828b9f0e0507266398c75038f183458941bd99de069467841519a1a343c0a7c14f0d5a054458a414f829e2c420dccd291a5606de0c28b0f0d922c420dacd1b035234720d9ccdd19b62d5c65b400b8016332c66c400b83ea06dc0ef8c9f03ba32440ed8c8103a231c40e481b5037206f40e381b300163f9c7f28c008017002c60741b3836630720e3c1c7184d06f60de8c34837306e462241b5836a31520e4c1c918c506de0ef81dd037e07440ec8cb3196a32846518c9d191a323c6418c7d18d631740fb81bb036e30f461f8c39185a04ac61541f7989a311c0798b0c83eb077c0ee81bf198e332465b81f3195e32746478c7b18e62d2c63a41f3996e32845a98ca283c3078461481a1185507860db8c2c83bf324c0d38c9483bb06fc0ed8c7e837f07740ef81bf037606dc6278c51189230f461f8c39185a04a461541df83b2317a0eec1d118d9076e0ed81d9039231820edc1d118dd076662b800318b1074663281a318cd07260da81bf18a506d60dc81b5188506e60de81b9186506f60e381bd1849071e0e381c91fca3f8c5ff41c9801630320e3c1b3183506fe0da81bb188106d60dc81b5186106e60de81b9184506f60de81bf1fc63f845fe41bf8016302a0dec1b3183106ee0da81b7185d06d60dc81b5184106e60dc81bb1fc23f7c5fd41bb801630220dcc1b3182d06de0da8c1f036e06e47ee8fdb17ed06e60058c04836f06cc60941b5836a06dc7ef8fdd17f106de0058c06836b30540d9cb091821002e5828c02801300245ce800a836300245cd800a835f00245cc800a835b00245cb800a835700245c6800a800f00245bd800a800b001459d80068353001459c8006834f001459b80068007001459a8006800300045998002834b00045988002834700045978002834300045968002833f2c2c5838b26833b2c245828b2483372c1c5858b2283332c145848b20832f002c57f8008832b2bec005419395f2002a0c8caf10015063e573800a83132b940054187950a002a0bfca81001505ee4e1800a82f327040054177911e001a0bac88d000d05ce445800682e3212c001416f9082002a0b6c83f001505ae41e800a82d31af400341678d72001a0b2c6b7000d058e359800682c3189c003415f8c4a001a0aec623000d056e2f9800282b317b400341578bd6001a0aac5e9000d054e2f380068273178c00341378bc2001a099c5df000d04be2d280028257168400141298b3e000a093c0070b3a0012088c0070b360012081c0070b320012076c0070b2a0012075c0070b260012073c0030b220002070c0030b1e000206fc0030b1a0002069c0030b160002067c0030b120002062c0030b0e000205ec579001102e62b18008816f158400440b585fe0012059c2fd000902c617d8004815f0bd400240ad85e60012055c2f1000902a61778004814f0bb400240a5857a000204cc2b10011025615780088127058c002408b82c20012043c15f000902160ae80048107056c002408182b2001203fc157000901f60aa800480f7054c00240778252000203ac127000101ce05b800480e302d4002406f81660012036c0b1000901ae057800480d302b4002406781560012032c0a9000901860538004809f0294002404d81020002023c07b0001010e03b8004808301d4002403d80e6001201dc071000900de0378004806301b4002402f80d60012016c069000900ae0338004805301940024027805e0002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2c341ec8b1887eb2c3404f861107e90f4e1e58b1b07a62c7447f893688932c4439f844889232aac5588aad092210b22bdca3909c22c62225cb0f0e86112a2bcc1a30176027404444839556120a1cfc1a5073d0b0e00082cb07e20b0a096c1a502fa0524096457795a22b5456b830916290c760d1831c843f087c5874575860a2c622b6c29f106d086e31c877704350406586803d005a0402136c26d16ce09c22b3cb130f3e2eac3ce40fb81f603fa1b2c9df06c915963e18b148ac71e6c58945618f322c4a2afc79f162515763e28b148ab71f0458a4555800e21122a0c707161d0eae1d58b1a8a7f000442741ad835a2a2229dc1af15d106c60d8857c8a6f069c314453192722c6a297c935163514b600082c28a5724dc58d4529800617c2293c98f163914964c38b1c8a37262458e43eb834a04b21d4c3a916350eb61d68b1a875f0ebc58d43b387662c6a0d5c1ab07d5145e0d486be8a17068c0444033834200ca180c005060113de0d684f6839b07345884079800601e2284c14f16161aba283c1a50d01089e1138b14845308a458a42b3800e0aca115c22b162914064c28b1c86bf0d7c58c44ff8e062c3a27ec6fd161d13ee3828b0e89f31bfc58744f583622bd21b3c36716310d761ae8b188013002457e44f38f2e2c4a07cc0f9161903de07b8b0c88f3068c2fc44758012160a13ec47508f22ca2128cb0f0d8e293c38141d984fa094467281b319ce2c346658ccf1976076465080cb19450946665825089e30a5c13b44ed9d9e0f7476844eb9626182c55686950f2d13a60f281cc89cb2c744c28bdf081913766af87471ac1135e25884c314d60d6a1fdc3fb03310c7e00485710b05010e021802f063d03f607e8b0c844b2c4439f822489a325dc4bd8b2a899701040ce44c994d628e45f08a3088fb11f4625425184a2334a1a8c3511f59131e1a88faa8393072463b41cf839e321a262ca5f147113067c384e11f1112f673e83711cfd12de6d987d51b6912d658987cf0d1a1e7a259cecf12ce3b42254c09d16190f8658e89a307c2261c451819a894f00140ce44a59be20a7c6f744a39b82370c6d98db51b4e2ddc6cf44a18f7e2c5224fc14d08c912761988b3f0659126e03b807503fd126616a83aa89230b5458d448f962a08ac111846500ca107a0e9c1d31621123614f882b16222c3426f805f03fd12260a58149090f2c544158b10890b2a9c5508b2a89072ab45588b1b05aa1092240c96312be2caa23fc2d50a7a10921bbc6cd0daa066a14fc29f16190d8e108820f033109661de89671635094e1b18b1884971b94373819a83e70fdc258842483bf06842d641dd8dc21b640cd41bf96261e7c5db879a837b2434484819a836b39f41bb8e7e82a32c744c48be91309002e23f8481036a05440e88d0b037a094c125800b037e07740ef8ceb19da07cc12c8ca319ba18f463a425998f6323c12c8ca119b6320c0748b0c84b332746458c9b1962330c6658cd48497092c6558259036632fa129c2590366094c6618cd7001633b2240c1b91a6911fe6a38d3684ff06e469941d184fe11fc1288cd703a2094c662447f99d209446658cd284a307446608cbf03e607660dd8ca683a306ec1258cac8377094423f848103a2076423e81ba8903072463c447f839e322223ecb0d188e018c62444699bfa001c6ff445f9c6e001471c4459963a391445b8e4688ab2c7478689b91e15114e7be84c31efd11467e481b11f9509567e880091fa5094e1258cb104aa073c0ee8c8c8497094c22881c9049511460e78c8a889f2c6471582e71c51088e1118b14839f320c04f8c848397336c66e866f0cd2067a03ecb11039601f40e7444d95561dc454c444b8b6e1c1a224c6a10e71111e5268a32888b1e7458944418f2a2c4a21dcdb31b6a1f94589422d845a2c5221bca33178e28ea21acb1905760674219c055063110c656889d7152510be4e789d1033502ce3808b0e80770cc401d842d084a02cc042819c8843052c111441f88de11c40ce441d8182030c0cc441b85760caa20cc26d04ee2de4402441192662c6a207c53d07ee14ca206c98b1639102e5278a5105aa0ca2202c98f1639100e2338b5f08c1018e0318b1887eb04040cf800505ad0fa658a85250a26088a1f3c6710ce62caa1f2c7610eba2caa1f1c75f0eca2caa18dc92506350f8658e8923113a261a1efcb1d0c5a24944c343519f4e3ea41a88aaf16350f764ba896f033d0f6e44f89e114650ec64ed89d903350d861b08b18874f35946bd40ff81fe2c321d2c93b16350e8e4ad8bad12b10596588816516be0bd21d0cb0d053604021cfc6890d010e767c881ad1f250e6e586829702010e6614a8340872f0a84080439382022c321c7c19f10be24ea07dcb0d169a03ea1c1c6c7146d027e04f8b0c87033a8475b437d9e3206ac78d43759f660dd21bdcb0d053603ea1bcc7c916290d2e1a58fbc86eb0d2c7dd43658d821a9c185435b8da228e21accb1d0c66262a1abc7410e8a2caa1aacf5d08e63d7a1a8cfa70a8e3ea21a5cfb7035e3ee21a4c78d0f16066a1a3c2f11525075648f81d4868b1b4451c43438c5a19621a0c20704d50ce63638a3c83ab24740cd416583aa2c420aec15d02ca067a19bcac7159e2caa192c429170210aa18fc14d09aa075a176c2ed16350c7649287890c5a17e218dc9230335)) (q (ReplayFast.packedGroup 6 0x14b2358cb1100ba2c4426f814d030207fa357cb0f0d8e1a822fecb13103617f2296c2e10a590f361e689ad1635056605a83c30339055e0ac81570cad0dce1b9819c8d5b153459446a38aa614ca044c09d01111a86587873f0d1a087c5d185408d3b1cfc0cf469990a614fa34bc1ed0ca51a3e7a88f628d0b357c0f78d608d0713746a682ae8ac312fc2a281b0839f3abc7618ed883772c4c2b08bb30ac506ce0dd81b3039d1a06743867f9cb639c233ecd5f0eb6358233dc629016511862308b8308c919e6587868d0eb613ea33bcf3f1ea119d60f082908c9336246c8429d86ee1922146c9e110ae14fa102c28d053a1872101c203040a0662339c687033519a67538eae8ccf014c0e646659e960d542f08f551ece187a30ec46d0c39194e140827b1651192634185068c831f3432046458a0e066a321c643161913de0f684f68c870a6c07b46418fa62caa31fcec71db918f676e8ef28c4b386416c8e1a85c70b8c2964283961e18941414635852e0d020aac4f902aa13ea314ca43149a2caa313c377146509461288625976602ca311cf431eaa3d9a310c2590339187e2f3859d069616840f08375052118762358b288c371f440cf46198fa214da30bca4f0d8e29ac51a46158d821b140cd44fd9b22369a141c4fd09fe0a0c0db826e8c1b180c23c45fd8d1a13ca266c46b099a11922fcc5ff08f10e3e58d82ed05d618241c745f7935216ec2fac60b10361962145c27b051609ba2f9c54b165117c640885ec8a8f2afc2a38b1a8bdf20342f6c6c310090fe629e83f88b6716cc0ef45eb8d9e1b2c0cd45e987e60fc40cc432b86562dfc19745dd8d960e7a2edc80d0da220120b0cb1b0c12158c0b0852a86f30de45de855c87f7151c29e8a9687f3151c54a42a387f20fea147c28f05462ca22ecc2c90a591666106820b0331165e166852c8b2b102420381988b2714f429945919552273454a458f93a627540cd458d963a22d4280458b933e0f3458d4589829611722c3ceab1d8916167558ebe8b073a0c74c44699cae39b222cc46908b116066dc8dce8aff36e46ea44a5850a368a22fcd8d1b4511566c68da884b7096c6bd40c18182355a227cd3d1aad0abe69e8d50855709e47b085991e9909e612285991e9d091613c82450b2e3cba13cc4551e79091612282ab0b2a3c0a122c2450b263bb2122c2450b223b5a122c2450b1e3b02122c2450b1a3ab2122c2450b163a6a122c245094a3a12122c24508be39ba122c44f048a09e41578e20889f113c72c424589de09142c48de689df114c2c38dd088a70a642c28dba85330a142c18da4850b0a142c08d8e850b096c2bf8d7c84b706e414c8d66837303041428d528183096c0dc8d3e8113068c060808f040a0222228c9bf0bb90e7653e85da855b2b8c35842a995da1762051c2a90145012e277804a837706ec15641cf8376333c0e7845319c5096e0dd825b08a233421a8c39d06a1167e2cf83508b470e742d145e78b3e168a2f2cf591ed9178e7ad8f6a8bc33d647b545df9e6a3d222ebcf351e8d175677b82b48ba73b3477145d19d963b8a2e7cecd1dc117367658ee08b973a8475c45c99d463ada2e3ce791d1d170673d8e908b7f0a9c73142139bb6084a2d7cddd042516b66d88dc48b5736bc6e245a99b62371a2d3cd831b31002e0058d72855b333c12d41bb855a06ec65442ad994a32f212acfc104a90a467df825484ff3f047e241e19f7e3f120e8c1d11ab5002e0e8800b1ab907660f08d4083a3169c13f82ad052207640e88d088b4f07846a245a583c2350a12acfc304a90d2e7da834a86a33e941a845a39f460d42263cfa1098d16867cf84c6873b3dec1ce459f9ef20e7223ecf7708f916767ba847c856f3dcc15b459b9ee20ada2cccf3908ab165c79542b59e120ad2158cf0705610df6782837d08aa3c4a1bec37d1e41165e2ca85971dfe1154787459786fa3c722cacee90b273b4c2c8cebd0b1f3aa42c6ce970b173a04252ce6b08bf113c72a42a79c4e0a9a144ce2505110a1e711828688b3387c13c444f855e116422f8e1d089e38b222fc45f1c75116622c8e48842737b4109424f9bd6093a123cde9048d11a66f28244855f162415784691bc612946f9446988d238022c4cdcd0b0f36dc2c2cda10b07362c2c0cd790aff358c14ccd4f050b06e469d425b99c2073a0dcc45303720a641428d0119be096a0dcc1b91a59114e6668451994a32e20e4cc3903910ae661b81c884ab0ae412a84511f9d095612a8fd685730ae422984511f99114e12a8fd4873b0e747c784531f090e761ce8f9888fb11f47c684531f0511f61ce8f96856f0adc7c584531f010ade1ce8f94856b0ad422a8f16856b0df479242b18562115478a42b186fa3c8a155c2ab08aa3c42155c37d1e3d0a9e15382ab089e38d2155c45f1c850a9e22c8e5085130a24153844f1c650a9e22f8e40851311647274287850e0a242278e308513117c71f428788b2393213cc279050e113c717428788be38f213cc4591c95084e1098279094a37ea13cc4691c11093e15b824f094a37e2127c4691c0d091e15a8247094a37da123c4691c0909161588245094a37d2122c4691c0507860f082ab03b2341414441e1837234c20e7c1cf054e0a1c13c8d02839f06e469741c9849e073c0e4824703c2091423e457d93aa1a2c3be850687b3) (q (ReplayFast.packedGroup 6 0xa261448625054e3992439c2891cc121c61448e5e85633bd415847078b7a1c1a437c0cb161921b65708559162913862708b1890d7032c586482190422c4a3e9c0cb161914b63e98b1c802b005429647e181c21f82306c0d3018a22d430642cf81be0b3a359c4b10d6505860b08b129007240c40146d78aa61b5a3dec7bd16391bae3758b1c859b0fc4166428d913e0a3224fc553093d1afe07386be8f6f101c3db456187921582434c7750d0e1b2c283444f8b4a113a18ec6010c260c72433cb0d013603f2422c4c310891fae45088550fd51dbe0d281988edb1dbc3b64837906e2c52432c29f052e1b863708b1490c71e043be885f916a22cc0cd485d95a22a6a07fcb0d01fe2d5407c485987be07da42ac4bf09762ca2429caad152d214656a8a96909f1de454a484d8c660af2425c68709e5212641587870be10bfe77982b080bb278c17f403380ba00ca423c8b503ee2a4a296c5950a592116235842c8b2f165c0cc4843939a2aa454d484192062ab441fc7710d7120c64818830907b16ec2de832890732c3c2d8873c8d171a2c2834837852e0b1a41acabb09e920c60fb88029053109c2168695098613e240bc2070d45200e55688018ee21e523ffc6bf03351ff61fe83ff03310496589812509e5016602c8b0c8edb180c3dd405980b20e82273cb1100be139c17a81f103d62ca235fc0df019e1db435f42bd963a267415e45d7818e03240cc45d58baa175a3fdc3c516511f9e3f384b316351fe64ce840c8feb2c3407e8b4507251cd676c837d8e6a3bbc1be47f39abe0f8c6b047f19abe07c46b047ed82262c321bdcb0d00be0dea32fc65d173e197a34ec7430d391fae45b83310dd22c623f4c58b133a2c6c16a83a88fcf3b3c1e18ed08fc7337466d8113161918f6763863d05611f86217885b0a7d1f7e58e891b0a011e9e58881830f4d1f6e31d863907611f664ce89908a8f151c58947d788e2051423047d38f7e066c45985008f971dbc30985f88f93066c3e3c62d0bfe1dbc3dd460d94d6077451842cf859e1832092cbc90881048630e8121024a107a3e2c0b10339056676781591da11f0e58a8d9d096e369c6de46f1961e16ec37846238e66188a3b3c7c3163918de58e86370ecd1f0e2938bb10a011f0622e80ad08c912d6589881b09691efe48a891903351ef645989150a491eee48c861308f11ee6244848c8f6f0e14164c2c9060614b23dac039065109f6084810b04fa0b5a251cdc3094636746d3427384e62d4413544e5963a0f6448b84e48d8b1b140efc5b103bd1ece58e890b0f63267429243478ee20d1a3d7cdb30e0236d23d6c4b1083512662c5899d09322c6a34ac695161d1eae2c5840c8f531ccc7a147a789b207fa1d7cb7d075d1e960a584608c0f181c0cf479f8c7618e40cd479d96360b4c3c9479b81ee2d3c07c4799813e254209acb13026a2c3c40684f28f2b2b5454e479396360ecc5a483ac8f23015407d478f901e182c32c47898ef22ab454e441b860a106a3bfcaad09e51dee16a803a8ee721fc29f4227962a08ac5a682268ed3017c5864767934614923a7c3cb0e9d1ad645086b48ecb00fc0ce476190f225523afc2a103fd1d6e56a875a8ebb271c5688a9c8eb71c7458a4061842e018407b47578dba2c4236bc559122e2a5a104c6d704122c523a7c2d509620ca23a5c9a30a351d26084810b165104fe09f83ea816b02d40ce473d961e1a4c52484f8868f2b4c1a342e785ce2c6239dc327170e0cba39cc58b07b2149a297cb1b155a1ada1d2cb1b074a14ba332c2b90cc9187e15c861e8b3f0ae42cf42798dbe13040e48625040209e22eac6df0ba9166e15c859a848b080426086df039218941228f5286fb1b7c1be45a58402169222cc62508b10a1e312828688a708040e484531ba90a2631282888b7f18942df41d984020762060c1c9040203020e8c20103a1129610081c909490a6610081c9053113be10081c909dd1cde0e4820108a6373a12dc2010392096a0dcc201039206e20d9c201039206ca142c20103920a146d445a78016169a2f3c2b90bcd0d4615c83508b470ae42d1447d857211f22cec2b90b39177e26085de8baf13042eb42b18dbe0ac215ac6df1df20ad239ac4c11e611cce2608f328e4f18ac317819a8e4326bc27a471f8c5618bc0fb471d82960faa38cc17d0302066238bc19d083e0b44213470f829a08aa385cb1b03361bfc42b84108e0b062c0c681988e07128c6c38d908e031f8c3ef819e8dff2444489819a8dfb2c3c2a08bb501651bee01c832a8df30dbc01f832e8def1e1c56a8a928de72c3c2d886f1903613e2377c297017e09c2376c1c9040206e41d3825b09ba3532375c99d0c621492374c36b06da2ca2373c2bb05be0d9a372cb19097a3a2a371c4bd1d0d1b6e1a585a106ea1b6a370c55b1792128236bc7731625189e52786268017080469b86d70015130679389e51e510806587820116250ae62608b1883932c3c0e485bd05711b7e77e83cd1df51b6e7e382548daf07640e846d389a612aa366c4dd1a71014602880350065138e27184d514691b260c181851465056e56989d7153904ae0ad812b0335094658787430d8e094235fc19b07621aa417c46bd939a2a7235dc9170d732b5454b46b796360b643058410874b2ea41d246b5949e0ce2359c4c3161e0ddc51a42cd859a) (ReplayFast.packedGroup 6 0x90a4bdce53163239a425e846882a7054c32c49799ce224324bbcb1d133222842924123824604824b8cdd7049d25a66b4890692c328d45f78a30921b3a1c486495d855e0e9a45bc8b716391ec658e862d0f610c061b48300855715fc1554953874e364a4a5c8af146925161d3845e8ceb19d44a0c59b127f131c1ba493b9cba39c249cce87126f243475746e38dc6243249ac005039524ce76187349263374c123492f874e364c6d346db85fe17843d48f551ece167436d492d898628e2494c89305f9248e340890c89df13bc22c45c38526085a154c2a90b8522265568888923b1e7c29249138d4e21a23c4cabb156a2caa2c1c9d715a21e22234c4690b05243e14083d103611e6e3cd8b0c909f2ab442748fd80c20672477cdb30faa36d20b0cb13103617f40b0819e8cf72c3c1ab867a91db2c7442f87b291d71a5427d45078d4a141a3eecb2b104e23ea214c42d0852151c27947858fba2caa39fcb0f0e7e1a342a047338f0a1cca473c82b1009049634981248ea72c3c3a185b701651d360d2885e82a7054c32e46819cd22c6472984bd0d011cce309887c89830d4426384c08dc739a458c8e5d1ce21b8a376c74d0ea6067a2acc5590aa62a6a0d3c1a7033d1b7e5158a948ccb23ac47e865c8c4b000c30d45c9826e195a2d0ccdb0fc623440ce44c186960dd433a42b98b420dd215bc5350a722ca2155c8ed11de1722065c8e701961bb213cc8ef0cc9080647380cb11da1ccc13c41c991da239c06587330572080426086df0c4a072415582b6848b23b447380cb0e6609122c1c8ed0b05114e06588e708a5172e47685ca870323b41c040c181960302252c0cb11ce129214cc0cb11ce0a62277c0cb11ce13ba39bc0cb11ce1cda12dc0cb11ce096a0dcc0cb037106ce06581b2874f239c1d3428591ce032c14245a791ce169a005c8e70016360c6cd434b91de0d2a1bac8ef06e924364768e9c9213239c6c0490791ce35fa298c8ed1d3d05d60ab82eb033e05d4298415d82ee05722f9c5510be5186e3e7861a92032c744ce86330a4903e604d80f891fb0f3419444f38d2a13ca09ec13d07d523ee31988048db723bc2d186da91f3001c59448f794921b44519457f8afe091a47ac78b13c62212479caab109d05965c28326807b024c0ce402b805600f40b247c580e201043e248f19216214a477cfaf10da3ec2476ce93163a246c74a44a39b5a128a1fcc53d0a8e0fe45fa8a9691d719745d086608fab1f5411e8b148ce716c4339415d89e605742b148e9963623fc4ce852a91cf35d41048d768e072c546cf8dab0e05239601e819c91c71ea47aa48e191be0ca23dac3cb0f69132636e84c891b30f2c46c45818b0211623d6c19d007e1eb246ec2d511b9237e2de8b0e91bb14f421648db85aa0cc246cc03f0665108e16a842291af36cc11c8db491ab25545f589528a7f066c3df853e81d3032c0748ccb19b606e2469c8d30197328465180cb16190dce6c98da706e522964388e74913f227c452819a8eeb1dd43bb819a91a7332c0d9412d8b2a04b2468c03100820cb242cc6eb10b123360ce82d3061916ce31885b291931a542af48c7848e36f46e948bf917e2a4a462c3ef08fd01b61d5806d0765091e399824688b31ccc22c424f8e66093a2d7c7330b5d084e3998212918714f41f7842c91832b543b88a9288232c6c5568410917f2f3454d42a3854612c4255484b9626182c425488d852a09aa3cacb1d13460f7c44685248c47245c3ca422190da245c54e421d844208740ff461f8b762c3a2e4ce5b1cee22f42e08e9f0b923acc2e68ec70baa3b742f082ff0c46187a45ece770dc90bf648582fc91772c3402f86429163245c549468b93a21a2a324cdc1094612dc32448af8986279c4f284248e031c0458948ad9abe1d8c6b043739b7e361c22f41b59cfa39fc0da8372915715045d184fa8d2b1a5458946078c0e2c6a454c7410e8a0bba06cc005033d01fe58a8297045201fc11140d581aa036419441f383e612c4453c0850859181e30382ec874b2c6c4b083a489ff1cfc27f489d80de08a21cfc9d5073d226e04d87f4913318a42bdc4d30af5225e58c8367168a094a447c38516362c4c5568b1d1236000444748959482298c51e488f96262c6c58e899d0c1614ac447862d0c62066c4258b0e911f2c743d982bd116a25144a188930bf2223a449c77d0f02066a28bc68d0f9e1cfc28b48919632137c02f835c911f07dc54e488d8c6207da445c6a90a0d22263b8815a891713842458a38910f053c35286a91622137c22e430989be0c22442c92115251cce6f088211bbd074639981d1110635520e8c1d11ad9220e6af8d611a9a2dbc6a5464596262aac279458f8b1e1912440cb0f101a1cf2184c553061121f6300847890f728ec5e18a3083772c4c55687710375212e5898aad10361df44254877805600f40e6487586c61ff41f548619d8e3d5476e82ff0f5108c658d82310a551ec658e81bd0f610d1e55586bc81c30004070836304060d1c58a46fd961e16dc37e4087810e0aea031c06316191f860fd81fe8dff242c58e43a590c20e9237ec1390df9057e0af86568b5b1bfc3f045a98b5a16a46d98db51b56367c5bb8d9c8ddf22d451945df840e1bba15aca9517a22a6a143c2b50bbd091e12382868e6707446b745df8e66177a153c7331e89)))) (q (q (ReplayFast.packedGroup 6 0x289e26189fc93273cdc4c94a2585422c3250ec485152d23ce52786c71469208e1b3802f06b9183e4e688f28bf717ec307458589663a9c2c2476394a62a8c27a46459022054a2b6cb130d26224c40d8644835306a427644f5904613d2233c46716c2118a1cec56d073a08ea34dcb0f06ee293c34d46218ec602ca091ced10fce1882090c1c70122107c214411f8242048c08f841e94372c3c40d873c8d371a1c378429d8d360a7250cc1eb03b50a4e149810f056508be0398067045d074e2308b83083e00b60e9802d03fd27f64fe8a3494032c6426f805f1402224250bc9cd11ed15962b28b0e83f307e4586420d811e083246dc4b111b50b0e17082c2942b0b7c1844379962a19043b583788e170f6448b87668bef2c4c58d8aad0bee182c42586310c5a1c2a4aeca47086d25466a58b11161e34dc26e895c87270e4c10b809f07b22b5448b895082d33b447678815103a28420b3c16902ce076a508c96b12e62caa3d2c5530f4926564e28994941f206c39f49ef85ae09f44f746b594d6275c35a4a0d9632134c170835c93e327c40ce4a0b833a0b441864a09807e01e23ccc28512611e4e3cc83928eff3b6c1be41f385aa07ca058c77f162502ae0ce82bb05be225a053c0a70f2602c40558896940f1a2c42f403b80da00ea502caab122e1d72501cb1909c207ec1ae8a01970a0d7a4ffc31513fb2fcc519499594d628e23a5c199061e00ce38c8032875f2c6c1d783ac8c9336443818dad0c9101c658e88a10e9501a64ca8b1c809f013c07f807100d20eb2027c04f00ce0eb2092cb1310360492353c60b133a1972142c8d30b4a35544b48d93050a1a9c58946a1961e1b0c35044798eee11e24fbca491465262604f8956930f0a644c444599b3e1162342cb0d013a261a307c60f08f108666af8d61161e137458886851391085610c821501ed27d604f80f693e71e1c5494431922e10c2453cb0d00be0a6c2728216822b07bc0594053961a107c30e80530526045410b46ff85ce117236fc305114e2c4c55687790dfe1b7c48049f1883e27be16f846693db16ec05949eb822e1872453c18307ee13642b984b1095502060408427010601ec0eb488b914e1092040c08b0102075a178c2f1111527a610f867905e902a61b080a906b9279e173835c8e4b0a7c39242c5858a088a36dc57f049e1b6a32fc2e10aed1806300865e895b12b41b6849c93bf203434984fa93871a544e143e592c60f924eec2df03392756379819a93a71de417e46db90e21b6a4ddc779155a26ea4dccb0d01f226e24e5c61d08c521463c388509393079c0ce42e585420b924e3c05706c10f964af82eb0b720f9245ec3d906b1214e3bc885283c7078c59446db9cb622f473b87830b823b1c29885d30db504ee098813b00251db631c876c938713ec3a381d68d1f3d2c1aa868e8e4b053c39281fe8eb31d642404875962a0a844e045658d0634da19dcb0d067621d415d43e587ca02ca2adc55b0aca2f3c58a499190be26424e0cb150aa626fe0a682228e1f2c542a9870e8d07113c4b486830ed11cde586807d0e6d26f6173895091372c34082889a815f050c2388460814f029c05788968523361c6c88291162526ee54b8bf515290aa66de824e84870aa412149b9823206724bcc8d312f10de61bc8b14936b3a2c29849b38b0212dc5894979889e25a24a5c94b14611f0e6c887c290672c6473484bd12f11ec641586dd135900264db8add1066002218ecb1d063a26743d8427f84fe09524d7c8a1146926b640788fa931315fc4c4824685633b64158457990e639d216ec06305b90836106857888ab33741f38cda8523115435341e183c20a42278c5d709e126ae3e18930935306cc15749a19d161e0a488cebb0b09242602a8078920f3b2476e43759ec60dd242cc20d10b121d604d879a90b32c5415082e881d7040c07586068e6718ac39946bd95aa1af2376cd5f0dda35823d8c803106222d442c45ad8bae2c32009c017002621d2096c20f002604b2069c0d301ce16b22d7c0c50f610a262d782888427084c14445bf8b5e16fa2e5c2130b7d09fe1a5827e83c30d2c0f045318a62172a451c5311d691e0e2988eb283a30744484424f9bb2093a3b4cd6b120d05860bb816082eb05d458d40e181a60382383cb1907b21da41b042cf818a0b3a00ac011002916ce45185b28917130c24546a98d2a1c1a146c911051917763c189cb0d521772120c063048108ee031823a8b872c343a485c316511e4658681070f210aae22f82aa8fdb015408c82168e6f0b5c10b44598e6e116236dc5d51dba1b6a07ccb0d0fda03e241dc82b0ed6201240fc22300ca08aa3c2cdbd0afd1a9e40f837288a73aec761424788a6091a1cec39d10750c4e316863103350b6e58c82bb033a0b6c189457d8d4e15f221dcdb31b6a10ec3c2476195be186c175876086a70d3c1a980f6874f0e9c22a499f963a26564cc88a10a4d13062ce859b0981264e3d48278931f27941f7884e926f18e442f48e78dba239a40fc9891b791c86525881f0e411a067618681126d19d61a58674898f337408c8cda86eb0d442cd834b098e09fc1ba8254931b275c51847b181be1ec20aec5470a7a05724c5c87d0335262625b8d9e930f0a8407b49859b6636d43d7823d0472129a4c0cdb31b6a08f411c82ba92fb0a9c7aa424380c6) (ReplayFast.packedGroup 6 0xdcc12788711cea3a2c3c18ec70ba6175413c87a905fe3b74276821f1625061e34a81da827f0a445638337026318a4531835a809712c436940498d520ca200ccb1d08621de45894017961a2c7458780bf10221b44132825f04ae1f4c0d28187059a1f4c12b825f04ca03cc58680bf00d62c3c58d8b1d05aa04f40c3801710221b4458c80c70192162c00c84310ef22c4a00cc131067a0064036833b0716012c0248329081604fc2448b130ef2201209fc3eb0d2a105458986f308c21de443684eb027d0cf658e86d116320aec197833111b6237c26184f109f222cc45a869506920fac2448804859b22f4292848f10be20144088b19026212243dc83eb0d2a2c4c27585ff0bf210d4322855f013e0014380822c827f07dc4584131826204fa0c3c917163904f658e87d300e22fac09acb1d114218da07cc7e30cfa24d410c406b96322c743e9806b00e222845f5863680d72c3458e80bf018e03240798b1b04d2099412f82570fa603e45868b1d049a095c12f826504d203cc06480c70b1611ec09a88b5134a265c58d82d50fa62c4c3bc89ad059a275c0c3813d13ae1de458d82d5163a01b448d87df0a2626dc5688a9d154201ac415882516222cac1df8a5f146101ae58a809b00d504f615d813d03320b042ec8917067e0cf41a3838300f90b363bc8b0d163a11ec4d680f3163609a4132825f04ae1edc2eb84890f720fac58a8b0f102e1e942d883e9082a026c25540f9962603e43688b0e81f303e408882cd12360b0424387770bf226b404f848907d10b3658e81110d462c5207ccb1316362c7458780f90bfe121c3bc89ad09ce2c34588805f16360b5418c804f059903e65868b1100be203c58d82d5163a197432c85b1122e149420688b307b21dd44d6865b1636013c07c82c1162a06943e4465b859a0c62273c9171179121e58e891b05821d3429242cd857604f403e819905820cf42ec41af83d22ca20c7c62906b501ae114806b00e60ea209ec13d001e121a0c3c2d50662236c5134135963615843e98b0f059a2c4c58e89a50b16061c26184b1035e237c326832b0ef22c740d287bf1022201424483eb0d2a04c409a81db0abe0aec0b6818f09d6217c2968a3502fe0bba0d7c81109f21a541f58779091220120c3c81116360b541948331107a0dac2558a1b084a1a5403a86a909f21de40c38b1d034a1efc408880502da13ac42f819b0a5a0f6417789e1035e1b4c2de87b914622c5438984e70aa611d22bfc4c3096228e2278c2bb0a0228d41ec84e106ce0b7c21a44eb8bfe17e43e5855f013e1f5411644ab8ef6286a1a3cb1b0a6601b43bc886d068e1dea166cb1b03320b04166447b8da22c3a204c5470a7a28da1dfc4b109b212aa1aecb1b0a860efc1d4435991c2199217dc32d11be127432d4291859a1edc442424b89be0b842bb40f3962603cc58a8b0d163a0444407899d0fa61dac58c87bd04960afc3c5880481e72c4c3e9825f04ca09a423d80f3161e2c744858291102226743058aad0d4e19140ae86a3111e16b409a840885232c7424787b2848f032c6c3845f11a61a0c1488b130afe091c47787af000a086211ec2fb0eb103ce58e8b0f0fa60994134899d12162c343d9848f06b20f64408825f049a1b4447d878b10922c5427587d3161a242c4ce835907b220443d9848f0da223ec218878b1092209c45a89b1136e2c6412f82e101e608f44a788f1162508f643e884703ee2b1c44c40f3962a0f64411835d08ce03cc20f823d106d13ae27884eb0e3908f611e8a4a8f172c6413282571622017c26f8a0103fe0b8424485ac891f1e343c5885e88f702fc5864477962a0534247413d826204f213ec27d08ee11ec3a446158d2a11fa283c6150a0d09de14082768fef23bc3fb40238fa61402010c02100462c6418282bb05be134c44b48e58472159a3fbc4b70f5e2c5400188d70339092e12587f70c06241430984788187228452c40698116239201cc0691639004606180390021296636889fc870712c45358382834f19f40d3821894af0d8c2994a55916622d44944a538d8e275c5358a388f87081c5898d870f8506c614081b08707130c1c18b0e8a1727342854a5189da000c0914a4b96262ab4305856280d323fc034461b8c362c4a370c09f0dc1142e5558a36811b023404b850a90a3151c29e8850948f21b41fd4a418c662c72507c55307de1f5a373c6e703390e6638c839890bb2b4442e8bcd152524461be89111db511364e6844c875f120450883ae932b053c0a684a0930f1b1c4ca48e78542017c0eb48e191be19823d8c8d312a1032e0658b0e8f0f1e1c47345bd89c2134c43d43e5860a23821c4c1d103b234da19dcb1d122e0e22024cb0f0b7a012211bc8df046d0a761f28b0e850b261c589425b867e0cea123c033048d051606f829c8067096c1424011802200ca049cb15028a089c049846085e3033c178479984b61e6235ec9170d791a6e073869a895b283c587413b860a12b2007c00f027504463b587b081d7044407545839206160a009c00f002528ee2708a7888131024105871c946f2a645f68a94841b0e1c10642c386060b0a4fac29f13e9279e1ec89e68e432a9c3904733920a1cca096c00f0259048e0918ece8d071a0c5874a2f803a006410c401f8046007c10c4a29924a17e2211c547155a120c58d8b8f0845)) (q (ReplayFast.packedGroup 6 0x10407d450790d618cc13544db83361a1c283447587ae136c23a452396261b6c58e87c70a462c4436d8b1d116a22cc0ee885f03ee196458745238a462c744598b0d0536084445a805f0db6145410487c710be07dc58783770d660c2c32c86e58e32053c0ff46db962a081a369cb1100be137c264452f9636240c29746b385f20b8444346a585c20c22148c9b105211a7e1828183077d19a6319878e8ccb0aec44b466385aa12c41f6888b061a0aec46c465b963a278c4f08a2b12391966352830a8c8b049c38046379622017c3d3431f852e134c1eb8557063d180648188528bdb2c3c52481da8bbb39a458c84bd0b8d108658a855308410b164368ad5058917665888d4b09ba06422e9c64912e117063fc8b1c8b371c6444641cf86fa248c0e745758eea17ba29fc80b10262caa24ac8b70986125421b451b90fe14fa0d4c1a90245145e3688b0e89e30b7c237846689d717047348e74855f234c15744e7829a07fa264cb11029a1d7a255ca6b0dba24b2247cdcb0f8624c2244c8ff0fb106466aa896883132674316860082f706440bd81891655121e42f83b1010911ee41585ec888b20b4320441787de205a20ac9d709910fa6568890315390e56320855e871b217c58c81a50f6e0662025c30500950e2e4d280f2870736ac6e04373949e27b209acb1d01e6103448c885e80e32c74437813517d601c21adc8a101e50d26450895c868f1a7c28b43459abe35843a8875516550cfe4128804834f22b40d3433d933a0cde3058662837b2c740a8899d116a06f4206431b91ee177442f42cd94920d12151c2a316390aae524835a8547242c4ce840c8523265c20640279cd221cc73a85c10dca0e043c18ec70ba617542f08edd05fe1ea47aa8f670b3a0d440f0893f0b363d8c7a88f3f06fa3b640138ec284f33b3c76883b911f22842132cb1905c222420ffc1ff1621097e40886d111f5095e58e899d0e66093642f80f284972c4402f8233962205240ffc4df03fd08b6259866883f32c6415d84df138e1b9a051c0a3071907c650c8b2903e2076a0daca63147e28e209fcb191cd206d42e340f59462021427081fe804f396c01340f38a362fac29240c39b0e0a1203ac85f05b61dba035c4e10fc1009e4198eae802f005c0638b0c802f005c58680c90bd1006646b84a70f5d005e58680c7002e22dc132825f0fa62c4c0798b1b018600643bc8b1d122e2c641fd830f10da1d6c20b807508c1006607a87d304be09941348017116e00645868b1301e62c6c16a880f163a031c0138257027e07e448d87df058214944d889b70b162c641828b85064e2c3c46f86d1142e1de4289847f0bb61a5403a86a90f7213e40b6822b148618a43f2806a83f3205c3bc8b1516320c3c3dc85db161d04fe587857516360b5445b8a17084a1a5409f87790fa61b444078b1d116e245c58c85250a022e142c589a503ea04f4454413f962204fc26f8b18827f2c440fc8b1909360c3a09ecaa1158e2a5a07ac7d3002e22dc589880f163a2e1c58784c30da228cc51a813d0d2a1bcc27d817f01ea203c3bc8a8d03ee17fc3cb40f58ef2278c0fb85db06360f7c0c9816d132e269407a413d8fa6005c5868b13161e1de42ed80c704ca097c09e80c709120c3c58c413d87d60c3c58c40f5866e2872079cb1d133a23fc29240c3961a2c7400b88b704ca095c58c83050e16275c0428b1100be030c2708a0308b607fa061c87b161d021636e8a6b146101ae24284448093293c0614019802e22dc58e89a30fa604d45f5851a802f1f4c58e801700e22fac09a401781e62c6c00b853d16261de458e8431161e09941348b1900963dbc73480f31636005c5898779161a203c2a38b1d1dca332c753825f0fa61b442ed8019097a3d2c1aa8e53036616940e8800b1b0e36542d48b130a7a3e6c5c0854705923aec4908391072a1aec28583fb1d9e2c546cf8f3704962c4413c83310aca26043818d910b7e369c3d88dbd08be1b6a00cc5d709121ee41f58b15082e1b5c2304017961a2c7477280c70192332c0798ea7163609a413287d300d63e6c58c8b0f0da2204416a813d002e066475d891700320b840258f6f010a09941348b19027a09343e9825f01e62c6c586806b161e031c0648017033200640258f6f05c22c7448b8ebb097a158472982d510221b447348f9b1dca332c0d98ea704ae162c4cb89a500921de45894049900a01242fd82a30f0e20bc4138b15027e273479b8291162a2c6444884df00be05341ea80f507ae094c0408467045a0aec119861c852309e4212877b085a0ca441e809b162611cc354867b106e1a744b68aa1158e0a42151cb191622137c02f81ff029a2c543e38b1280932c743688811100a2c641648917009222d442381f7159e2b1c1258b11104e0cdc3148a630af60a8c51c404996320b8458e891700022044368870b0a0228044db8b11104e0aac00080630e221cac50686b30092252a155c6c5033607dc47a85bd158e0a8c3148a32810b22f4292840d1402123c4d889b7162220143c38827010a27343b1813e810b06cc2d281d1001615946cb85a91ca61c0c2df8d9f16220d547a58b19097a39a479b8279084a10b4042846f086a1ec43f383731626093c47788711b0e0aaa148c7e50a7509e66cf85a503a2002c2618d370d06365c2d487530e0616fc2e3838112a2) (q (ReplayFast.packedGroup 6 0x1c2c404882908722802018c633107a0a4440780170f8e14f416a829f0d7e217c07982ab0fbe29641e683d90986290c40b806108fe222c22282bb0d2a0c9c2af8031038e02d43f4418f961e1b443118aa1090a063c314817f146613ec343885e8a131f1c319853d101e1afc42f80f3055629644cb84990986290c32081c708fe1a542af44b58fca0ff658d83cb011e225a09cc57910f904ce09c8133114615042618614867b3b3c1e08ed0866f1cb40b08b1b00c60a7c19b8b188033231c00c87ce866f2c5429e84e7082e1edc28442eb962a1a942738509082d058658c8b0f02c2182c031833702662c745868b190c66267400b82bf096a27d45008ad505ce0baa0b0c16107fa0cf458a8b1d00c618cc47f80170e3217041ec868482c3160c3968b0f16322c5419e829f0d4a142414f8b1d155a154c305863311fe267409b81610d62202227ecd9f09fa2c52284cb15040e1c6402689c08833396c3c1433d87de2c6419e8883083208dc58e4419963a1cb4031848c846f1cb42848237066f2c3458e8633133a0cdc15f8816867b106458e872d0c66267409b880f032a08dc0b7833c8833106458e450991fe142458c40f992a603e42d245098d7e2c34399860b053e203c0318633133a005c42f8991026e0afc10b8a59136227d419b8a430dea142444687a0891b2c64586829f0c66267400b82bf00c2085c58c8b0d053e123426f8807140200ac22b89f088332c54368880f0c66005c10384190c66267409b8b190e5a203c15e819507b205bc41180db0d4d220e4418572914704e409980b29107060c1df8b18835f3b3c76881a907820ee40d7487392a621ca0cacb1d0c660af40ca839c835b284c0d64237825208da3c1c7090f0513f66c384fd110522766cf8da7162a0aa412780191133361c4a248838f9e00644634337933a18cc40788830cd104de09b8133066d08de099823684872c6c16a853d076508de1218236912f2c6c16a853d0755223641688250f11222666581b31b0e36446d38b13161a091c3c284c7130903ee103807e805300a401880fa8a2f12c4261851714651d5e27084d30ead221e58a82a1137d22164818a9c9107043419e487d897a2682439cda70f9d09462dc8250871f23fc1c74813961a2c5404d881290e30f643c84849933a22f23a6c4d30e990b961728b14907b246c58e4833916e0f64280475789be1d5c518482b8eb636243244823802e0dea40bc01706f50cde4078336877f0fdc1df4813913a1fd213bc56904ed1a86587880d0d41202e108870481632c4c3bc80b0901314f452b480789be1f2213ac27516d609c2402c4bd16311fe61cb85308bb3113c2ec8d388f27352c3c947838f060e5e7348e7081772c3404e805f05ae02ec1cb47e5802206623aac3690ea91f861b482d106591f66104820705fa2c4a3e9c55d0e4a156a227c44f12d21da444182ae8f9f361c58988c70d3612dc6cf89448f970aec01f832a8c4316e431047c99622017c14d807c8c6f34dc0d9442196220a6c31b420b841610823e1c9df161d1346268869c85d70bac46a47b98cb21c0a3d8c2af1289128658a882b09411ebe04f8613161a2c5414b820704450496589860b157a0492180c2d1060110ae2158b7f084d02d646e888b01691e9e6d382a8836706cc4b48769110626a23c9c7591aaa1da42ec8d391351174e5878d3709ba25e22d3c5a70ba51dbe22f86590b521d6c3b7478f88be19642d487030edd01d645b807481831d6406047839d1a1e0a3b0ce8d114514c674685308ea33a2c45144eb90e613aa384c8731ced1b0643884ea849f36fc127469b9b7e24c21c4c3891b29198e1c48d9680170e2400541d183a2365232cc1d11b2d117e0e8800a8197032c22f45a58196364a227c8d3089d159646985a4836706cc22741038206159226dc89309b5030e1828662806700cc06145098f9e1d821dfc305077d0a160198284855b1b0c41388091009058e386817f02c628ec28482ad14f50e2e360865885230a4458e430792162222155c38b163901ae535806a828b27341554011860e0042073c0e70289070e30881c289eb29344d284f481e703cc58e464581be1a6a007c17d001d03b607686448d071a0c3848e53163a268c45080f28e1318cc58e45658d3a1a34384421384261a0c7298b1d11421c02109cdcb0712332c3a881b3042615944b88d971b0e19223c6c2670da51e2e48f87ca8ba716a42e9476f92e2084a2e9c5d304251d8e363875f949e2284519475983661692341cd3703b207440058d871b2a16a42df86490eb21a0a3adcb151b3a12dc1c14759999606ca00cc8ef145e22b400c46cb85c2094a178c76b01be1b2c34382f08eab0b4424e42578c66095a3a8c00b0ea216a226dc1f709b51d466c38d948e9b0fb4278471393ae183222cc85f147902c6589860b01610a6614c84588c7b3cdc2e785d50c7a264a380cb1d134618cc07946e791562c3a30fc61f10511b6e3198b1c8b9304cc2e446b3842e0f643c9445993661162333c2d50f691826586805f0d09131658d83cb05aa0eaa253ca4309890de64128378848b1f8c26384a70395080612282011ec914de58680bf052e226a27cca2b14a90cfe58680bf0f2107be58881ef16220a843334045808a13e20e2c76b100e0cfa0e1c6090fa2259429b4041838a070c07b402f805e) (ReplayFast.packedGroup 6 0xb042cc8695028e0fac38c400f801e1f92066cb0d00be0a8458d820d00920b541e586d10a7a27f426183ff0bca1dec23f83a9170a0c3c193814700ee033406880f5042e1f6c41945e585aa0f2c29e83ff016a178e01f836f064d0ffe16a83ff0ffa0c3c3da45c3926e1eec42f435f86be0ea22dccb0d00be137c1b7803f0df2041c03c8327061e0dec0f484bf02920f5c1ea834d13950e8658a8ad50fde1b841d044e9836634da231c13310da2c3402f837b0c86170c0a1809f01de0b7c22b842f09d206721afc0670741050e20f835f08c6050c0ce87c50f390a762dc8828847b2c3c14e868d047a1b9a28dc8e30a35174622e85570c3916ae303819e83c73b3c768812307820ee40f1437986fa3b0c2ea83790bc20bfc15c88e30b5309fc28dcf670a35168e31f81e18baa0bfc2f088e305723d9c0f0851b8b3a0722153c2a70bc5117e3d485e287133b2476f437d9d8e17421bccec71dbd0d4622f85aa8697117c2d442b99f36179a12acf9b0b4507267cd82b882f314040bc8524801707241c481d91aaa0abc3b48d91094625c445289a11d8e3b7417f87a91eaa369c4638e5b1ce224347578ec31db20df479f8f511ed211f449f800b0b5216fc36083810b9a17542f2835104aa0d2c7e34197832e0de2093c51b033501ee238842b00f61182081c12702050b3e3bb82ce82c3058458d40f9836603e209bc771026d13f627e8b1281f703ec58a46118c5a28a2303c621161d16964038b1080970fb402544239556108a1e7c56b079d1236317848c8417082c58a4011801a004209cc1391631128622785a488cb1284232437386e62c3a1d2c9030c02263c436813286d7293c40683a4851f0534230846d09be13341b5836f051e11da2f4cf670bd117ae7b38ebb10c117a62ce8f3f06a21a3c33a45c187b2085a099c4df0265030606089688b6b1db442f427d84fa137c4f7814308c115d61c085ce880f101c352455f900a2432250c86d137a119a217c7290941063e056818e854b153c152847483cf2c6c1e582d506660aec374809106b9063e58e855f031e079a0f7cb15029a21620f3c6dd161e29243e1871b0e2a28e44b089cf13a222d449b8574831f063c3688b0e831f063c58641bf8b2a1a940cc418f831e06fc45b8b0f14921f0c00b8b1900be2c54150814d09be07340f781e7113602aa0dfcb1d0c66203c07986550e79063e58e8b0f161a2c6402f86d1101a1cf43b584df031e18cc3e389ad0caa1c9450380f2831f2c74587880d0da21cf43b587c7135a20e4327842f031e1a2c3d181be8abf2c641828b0f101a1a4c36f8b1b0da22924022874e858b0fc42f4820305890de61bc8b148aab2c546ce84b70f4d0b3e31582ce8a13267433444e7866e2222257c08d03310f3e2578545079e06c2246c6cf03bd11ee66589a90c6611ec6a644518d3e2c62221c1b9046d04560cd85eb0b6a04544e480b2874b269c41a439d898e0e6e19b898481b319f445680d8872f0e5c3b0433799ba19bc66d431b8da229344fe42f98dba20ea123c247006503b66da80ed1b65091e456824685d71de428540d981b20862166c7b70fc9099658a876b0c221f443e9425d8e921aca120c7cd0aa908ee5568903127908de6cf8872846727a40cf418f83062c3c42f88f682ff1de4502416d825e12dc154412f92a60652018c0310ef104a63008ea707023e6c300863d1d4e2682087c90d0ec100c601880ad963a22843804031963a00c4285810f10822c6c16a8b0d15aa2c64396829f101e018c3e38917116207dc1fd884713ca137c09781290e1620a44118a01002e11c4056843f10ee23f2087c0310e5a018c0878b14826702bc4f8410f96320a7c58e891709ce005c13386b102fa092412e8b0d0266043c18787190ac209944248b1a821f05f4218814d1632137c5868133061e17a438c826505c20f541eb825308c60dbc20f861d0136043c1cd4133961a053448b81a30d0a0b14423870a80a3110c4614031846620b4441872d163a1f1c0b68233163a1f1c3198b19161a20b402888830e5a0a7c4078063161e1b441338133163a2c3c119888300c608dc58d83ef163a20b40188508826707fc1f7814f091a2c6c29e81330476114453f82cd161e28ec521817f0166076c09486950d0e063c120842a859b0b3442f82f913c50b361f78b1d146a130c46e843f14021c2a120c43f140108ce3968b1500a20a7c0318b1909ce099a028c051163906566cf8da71132093a09bcaab0d790146396888300a204dc41687c702d9063e1ec852c82db203c58786d114921a4c37e883903b60904217845106360b3453f817f1475058616a853d00d904de09b816113ca0144441872d101e2c3c3688a490d260b3437e81db032605b41ce41378c660144396880f1636182c55e88ff133a0e9409b86070d221e840b5819482c31cb458c8051053e018c29e8a0505d5014658e83ef101e058458d8b0f0da204cc3968d4d199634dc4d48017066e2c3425b853d05aa3a9c79b88831ede394c75d800b0c6e198c2d4829f00c62c64772818f070e0e1438c80311e960d5411984e7100e0c3c0cc87e50e9636743ad8051196e237c2df812301f220a46d3841f05521f8c1238026831f058458d8337161a20b4412888316322c3c40787b70c661b443e3853d05aa245c148818f13c607dc42f81a10252))))) (q (q (q (ReplayFast.packedGroup 6 0x7943db826f04ba20841258149025a1b1c0eb86950e8e13ec37386a909860594205400f8046003c58c86de80472c640078b1d161a008c082801706f60f6431982bc80472c3458e800f11fe010c42089d30c0226ec58a89e510da05342668b19074a02bc26f8461020e15dc236802307b20cfa021cb0d163a003c0c78b0f101a2c6402f804300920164150808b07b21e6c04f809d0436029445b8983116622d44bf808310be081c3ba83b1034a1a1c434801706f6004419f87e5029e0424085810d0ffa01d416588e5044e15442a5885511160bec1b682b6814b2c7400788ff1201022e58e8633057a003a041c8b511661db43ff40698a7a1dea02cc043161a2c6402f8b0f163a003c58a876b0eda2b7c35f80170b6a0c6c52c8a4300b20f644d889b70c86190404f855b0aba065c44682ef090214ec4fd89f910f5016647f8151080a18ec3ed879f024e21fc49383a280872c645868b1d001e23fc4c784df00860c245078a15029a154c24f819d05ae1334236802307b21e4400b40439632003c0c78b1d11fe263c1aa8f4b161a332c3ac8d3703661964587880d1ede12cc79b8b151b3a1d6c3b584b708f6005c75d8ee50086394c341805907b20dec50081070212042c16f8133083e08642a4854f12a621542aa8da711ba361c75289450f0a009c2864059963a003c31982bc80472c34150805f0072096c01f807903d2008c1eb83d5069a2ca41e8832a80471e440fc88b70045010e58e8b15002e137c00788ff131e2c3402f803907b20dec3218107021a027c0778133038621b458a876b161e1b4440688ff149e0dac4d7842f008626dc11e895505ce2802021c17312ae040411e81cd03262652007cb0f0ef22c7448b8b1b031e2c3403483cb05aa010c1fc8b1900be003c1f6830509621d54586805f16360b541e5888b0ef60b5c048801706bd003e007804305e22c743bc89170da2275c0ad84a70db62a9c55085db038a20b4177858d0a5a1034309817b05ed003e36889d70862005c58a820d144a226c0668011116e1ff437c877b001e122c26b80a7033a05040e680830116109a021cb1b00d20b541e58b0d163a245c00b829b00b20fb40c183cf014a010c58c813b010102960c7805909622c741f68b0d0536005c58d82d50796245c58a8851085a222c23782d71632030c3fa809101e90166586829b0ef22c7402c814d014a27941f788b1058a004458c40a580b22c3414d8017163601a416a83cb0ef22c7448b8b191136034426f84f100360292068c133083e1b5c24884bb097e020644d84df161a017c099841f10da15342ab80d108cd01663688b0d0536063c00b8b1b05aa1de458e8917101a2c5456a885102422c6402f84df00b2332c3ac80691636063c58e8917162a048458c8d37036619643ad8779101a11ec25e8b0d00be214456a8f6f0536005c1098e530492099c2b08e690b8e3aec0f289f313c2278c3cf808109863b941198107097a2c543688f6f101a0434082841f08561a540aa81a9025222942aa8953003e19f410c80d907ea0b7c18083bd0c0a1862040cebb19961d6432c875b097a2c3402f818f162a0484428829b002e0b54216888b08d611bc16b88230fea0f641eb809f1dca05cc0d389530aaa229409487e702b206bc15d8a0880b30994040827709be2c3402f86d105362c6c16a83cb0f6e0164261825d049604b40a489c280b3137c586805f0536020458a8017085a11bc16b88230fea0f6404f80590fa605cc001861a84ef27cc35d89e113c62a9c550879f0bb60be441682f504ee2c3423782d7046509de21584910d2a130c4f484fb02aa0f8c1fa819f136205ca12ec01116360b0425a423390460f6420685010ca2170a117cb1b07960eac164808f0e3107960be801116361edc16083fd0e3104864f283ef0ded016658d830d02420ea41e183ab00b2052428986ff12b50166586842d08de222c16b8b1b02420c341d483ab00ce016416040a5817616e2034c779163a01a405281e50ae610c20f2c3ed08a1050e04f88ba820319e42d540a5961a2c6403484d9163a0fb448b8b1b014a28940a6801703060f3c18f88e7022a1e440f4810107b20f5404f861d08c9045644d84f1161a017c099841f033a21b42a6846703ca0346173825c814b2c3458c8017014a041452088a6814b01a40c78b1d16362c6458a891710a20fb44068115161a0a6c00b818300be136421087c9029e0344052411594821e1a068c02b0742229a052c6d1033a0b4c06840a39d760de2050c2b90b5101a65868779163a01243688a4f1142005c3af89af09c60f6c4f289e30f3e0a6c2ed872f0142053458c805f1136229c27286d309e20734304871900d20b8423340a1963a1b4452789af0ef21d7c4f183db0f3e176c3978b0d0536279402488a109c6203400b891716362c544288b1900be229c2728107020a1e6c09980a116322c3408281070266042c02f85150a26153c2a4814308c60b7c22b82e1022a09da050c0a1161a017c16f845705c21cdc08a40a19122050c02680a50676028c0504115839a1c640d18114808700fc021873a83c708bc1d441af835e000c0f140f580ce0ea2068ca4f101a107c14e84d502660674466886d000a125c1328232801f2c7445b8049031e0e145868b15041a0b541e586d10a7a20343bd84c3001e0aec19786fb008a) (ReplayFast.packedGroup 6 0x13469b81d9161e372c45f886d15aa15dc3eb846105c2080c139881f0456088c23b82bb03a6027c01f80570d8e075c04a808f007e137c58e8305096215c42b5870700ca079a047cf6f0ebe394c08283cb05aa023c195410596363a942598a5513ee39a409f8f37070217342ea85e1057209fc0e4859d1ece238c17f863f134222944b887b9199606ca047c495064d01ce0118b1d122e2c5456a88bf0ee2210458d83fb107e113458c83cb05aa04140478f6f0d3e288451680c3060a12c409d83cf0ae202441ae88db09062c3404583a90dd21a54329807303e20a4a047c023162a21047538b19020a2c7456a844d021a0d547a58d37011d04160118b15163a245c56a88bf11421e52077c29b0495007e31f8a2f003e048a05dca4f113e10da057c0230022137c0774089922e22fa026c023009a210458a817d163a043458c84df09e2022400d805706de02ec38c830f0d95022601188411206017404489e1162a043426f8181155a03bc5b384770dae1e04449885f0dd502260118841162a043426f84f1155a240c45f85590aee02bc17080bb0e3101360118b1d021a3d2c48b8ea716363aec08282131ca6003c0c18f6f1a6e07646e582d5163212f41aa8ee5009a273479b8089024a39a42e38381024e151c1c8883f1d9e17342ea85e1057209fc0e4859d1ece238c17f863f134222944b887b9199606ca093c023139a043458d82d5122e0f2c5b3817d09be13c45868537017e047c25f84bb0102006c37c80bb061d04960118105163a245c0868b19009a27341aa8f4b1d4e060c7b78d37011d022658d8023059208bc38c8547107e2c540448b0c82432734285886313ed047e2f1830c811f008c10984bd1cd2171c1c08f371dca3aec72981d9001e372c66581b30cb21d6c4b888a513420de475789231356361c6c8404d89be2c6c16a83cb03022d9c01188bf10da2b542bb8b1505c20534101871908c2088c23b808f009a178c20984c4821b245c4eb885c82173abc4868804821317442334105963a245c58781851142060c3ca875e820309fc17f851a81eb072413f40ef8412080c32f8a9680b3357c6b087f1043207ac02c40dd9d860372070c5390361037615880db91c63d9c2ce85cf0e6a175479f82a71ea20dd2005c2010015035e524898681ab34dc22740d19ede1672052c16b088101d60c1818513f9019602b811f05ce2c5447f803912b2259c147803f00f207a430e83c703560d34195403d9da218fa011c023163a00f403288b3116a0332032cb19001e2c3414d80bf00ca09bc0118b1d11fe017c03a4065807a2c740118065116622d406640979336207441a4065807a2b445868b0f012e15cc0c2803d13fa29242618b1d014a2c6458a8537030205f401188ff0ade022c02f80bf01a201240328107021203541ec8609061e1f943fe89e705960b6c26782b7111503560118b1d11fe1d9a068cb0d161e025c2b98185007a27f4524802316322c7405380a5148629342618b150a6e06040be88ff0ad215bc02f80bf12c61d9c1ec82ef0c121e44003830f0fca1ff416582db093a222c29a86e8814f293c45089fe814b00f458786bf163a02943e3885e814b2c3458780a70986293c01e86bf030a008c04b8b1d11fe15cc58c80bf0f8e1d9c05286eb07b22764093837b14620b6406e80d714060ca419a8326814f025c58e803d161e1afc0c2857313fa1f1c42f40978046003c58c8b1d161a02fc14d803d00be2c3c00880971632003c0088b0d017e0a6c0118b1d11fe00f402f8b0f02fa029c58a85df01a2293c26180d503de2c3206ac30f0fca1ff4165888f05c6035456886b2812f0d0404b8b14816f02dc45b807481a3060c0c28b1d004600f44fe88b3116a033655689d711260fa205bc8c713020394071832a814f2c645868011163a008c01e805f161e025e35f88ff001e2c3414d80bf0f8e217c03a80a501c209b2032cb0d05360dec3fa83d9131100f60078b190022137c0458b0d00be0a6c05f806516ea15bc2b4803d001e01942b4856f16322c3458e808b053602fc1f780a707de01942b4856f00462c645868b1d11fe2c3c14d80bf0a1a147456a827d05860dec3fa860b0e320f6404f8097037605cc3128132814f0a2c30e80a6807b2c540f7870f029a14dc20385530b2a00f438c827d08c20dbc01f807904de02dc34b40a7961a017c286827d08060b9c1c94065801e2c3405f8b19014e0a940118b1d11fe12cc75d8dcb199634dc0d987590cb2361c32489710b4e364426f8f4b01160a6c1f7835500ca1a7c772827304e23dbc0be828104f6187424f89ab019a049458740cd9e6e2ab440089e3019a228442f8e530346009c1668ea4819b003c58680bf1632008c032829b04e22c7447f805f00e9029e58a81ef040e101c2cd406587de2c34152801109be022c02f829b017e0d8c03282e10586041c1b7803f0a2201e4201845d03da11b40e0865304dd01961f78b0d054a004426f808b053602fc1b182e105861444282813308061174082846d08d61fd4329806504de0704159861d10aa243a052c5af0dd61ffa01ec14d0aa6127c3e0803c81172c3405f83d502160dea041c7c713a901d606d85c10ecd01661da83bb165101264ad88d507b2050a011c00f161a008c58c40439492293c261803a8047017c58d82d507962c3c14d80bf09be)) (q (ReplayFast.packedGroup 6 0x22944d081c30baa17846cf881b1a6e3aec18289170ece1c2c6c38d911b4e078458c8ebb00420fb4258830516263cdc16a8dcb1e9632dc43689430fae3b4421a85a10c7e23bc06582ff118e1604471892312f6074c03941e1917e27844f18a2106261d4c10f80f309da0f3431f88db05fe260447188c7039f073c0394195922e013441f87c71442108c10086950de5055658786c7163a245c39088a102aa1e5444a8767117e2b1c17740a196262c344e6825b1632077458e89171556142c2ac82090f021df442f870b04da273458e8917117e142c3c0877d10be1d9c4a18ed11d7626c45638acf1996099c7b7825b163212f47348ee51d4e372c7a58cb70aca078410e84371a7228fc522844f08aa0d143dc878f094206e40ca85c7046e0e0409c89230b9a0282136cb110da605341728a0105c21c62133cb1303ba2c645868265161e273458e89170a1622fc3c0877d159e2b1c42f821c84cb2c440a68420843b2c7448b876713622aac40d869314921b1c27a835709f5077658e8917162a2b545898771016e1f1c41f884713c208043b3821d03ba2c3c58a8b1315422a9c05b891716362b543b883fb05aa206c45485b104b908765878dcb0aca2c446a680d50cb220ac4b88b1d162a2c6c12d8b13016e2c643e38b0d122e2b543b888470ece0f645008ea71cd212f46ce84b706a2087472985cb0b8e0e044d889b7107e2a84553820113c227941fd8f3705aa0d547728f4b10361fcc1bb85b1105234dc21f82af0842254c7b789ab021509762a080b30d2a22ba12dcb1d122e0614589424f96322c4450082e100be0a6c36480ef0bae093c015c02b042d08ae1158b108183367c65b85650f720e0c1cd80c084ab1a54211424f96220a6c42f86c90b4a06aa0c2cad50ee206120e9ceaf03a5092e2d885f484931d043a284d0848f242c15a8aad162508f60c1804a84771b5441c40a18c7e0282119c81b0b76268c0ea40a19d5e24cc05041038b76293c08141599e963a9c0e181cb03a6175417f8158845b0abc07c40a39e960d54051421d963a228458e89170f2a01320f0c9cd069106161168a9281430d5405040238716008a00fc1c303c23aec00f803281b308bc06c824681ef2c44150821d01ed041665b844f1b22369c154824f073a032a019cebb06fa32dc08281e1030a00ca117cccb1b3e32dc1578d87128a2c542738284845b2fc454b422b8e321b4a050c2ff050e25f405041ed8112268c305892903da0a32101cb1100be22840fb8a4f0b7a1b24264420183ee01320f8c8a10d8e23cc0f887310b6507c64d1881b0b761d8c0ea81f682173a9c72d84191ce2042c05141ed90ae251c11d4105914a396c08241eb8db215f200dc9a100350416738810483cb2c6c24081e483d30a6c38c826a83cf1de4315891f0f1617e4586809f10e907963c4852a83ab17fc1a14109963a228408441d38b0e24420e5c4530711070e75d837c8383175c31a41418b9a3cdc1aa8805028103663f180d8837721dc35941b3962a053414a8553103d06c623584bb09ed06be58c82e10606094a055c0ab163106ae58c8b0d00be280403089dc834f2a9427a40599636357c6b087f100b207ac3fd8242820b04142af41158ae6069a076c1b31b2232dc6d388c70d3603b408a40dd9d5e0372054c7070152132a06ec90701b9069e1fb869e832f278c58e81f70c6223b20c9c1d10695063e258830505a20da4198402f961a00bc2194185824a18fa0bdc6c7014d033e5868055005e0d82062cb1d019e031431883e082e7372c2c0416b9e963cdc7588ec307120bfc4718f6709821a3c79f87350b0a1dfa089c1130fda0672082c39706fa0784082822d0c7d059658e890b145616bc37581f682272c34089886682b704ec34d415988be238c2f441558d8e20643a0837282a30c84191842482870a644bd413b9a9604ec58841419342168a09fc4bd136904ee5878d3709ba1ec2094c6330be101ce79b835500e5049e4a286cd0195049626383370351028615380a0823f29243638a38822b072c0654109951e1e52082cebb06fa3b0c1c481e0820315942ec40b7922e2302047cad5011d02be3318702811f240c54b402395aa075445f4011955a1dc45698884801f2c64007808f029a008c4f28b1d011221b4026829507e60fc400887e5040612a4111408f963a003c4f28023009a2c52045c36f11b102064e689f680e73cfc7b3868f04aa11f40e4827e80cb2c3c40d83728037173c48685d50035013656a80888037178475782b9120e0402007c023163a0434039814d052a2c6426f8917009a0194047800f1ede1a7c51584b10ae215ac5868537017e239c08a801b007e0cfc39c841a801f008c04588411b3e2c74086891700e62c6455680af0966023c7298065139a3cdc25e8213001e0a541aa8f4b1dca3aec0268d3703b2372c5868ccb017e017c18881b31b0e1ee46c889711b4e1b0405b8e5b0e121fe42e685d50bc20ae413f81c90b3a3d9c47182ff0c7e268475282d50101022e047802300ca273458c8b1d021a01cc48b804d16360b54040c3cb029a0a5426f8b0d0a6e022c05f88e7020a12fc25d8081067e07a437c834d0211041626f811f0bc6151409985570229023e0328b1d122e22843ca4065963212f400780110046084c58e810d00e6053414a84df06aa3d2c48b8ee51d76) (q (ReplayFast.packedGroup 6 0x182c2598b15003600b46e58d9f1d4a3cdc5078aad01d61adc0bb86ed003a25c475d8289161e34dc40d86c70d3a032c03284c301da248c7578e5300360fbc1aa8b19097a39a47a58cb7004e3b0c7b7873500420c1434f8f3f0b421fdc6a5800a806719ac294402f8e4e262a016cb1900362c542a98b1b161e204458e863311fe2674016814d054224043de88b5040e0afc45b89c10e1e207c04f81f916260b3c11c85090eea19cc2b3402d961e2c443618b1b163a267447f86331022006c58a8553052e081c15e82bf0a4a26c44db88b70f7a22d4589860b0d4e1dd40a98017102600bc01683ef141e107c0ae842b14161a5426184fb0196025c55a8356805b2c3c58d8a49157a032a00dc01b1625008e36e853f0fb9007e58884df06de015c01681af0e31006e039801b1636182c5568601163a18cc15e894311d1006e0198b150046007c039880f0ef20bac36e8b0d04d20b5458e80ad122e18cc47d8b19027a0a4414b8261105e209c0378b0f0c52026c4f289e301f201cc58c84bd1cd202b472985650046174c32c834b00661ee42df85c70ef2007c1758b0d1996203c36e8b1d11f620bc48b813d0c660a44413809b01a622944da89e3161e18a410f875309da098458a82971dca0d541348f371e96124c05e84bb1ede073c0e4885f1d4e17e400d809f1ce21fd41638e5b013202cc6a588bb110e0f5c1ea86ac81f303e458e8633122e0a4458c80ad0dba28ac32d82ab079a069a07cc1cf10be17fc2fc8429013e107c3fa88b711a1026e587862900e6008c36e8779146e2a9c242835714c6076c2bf825480df2c3458a809b0fea01bc16340d38aca174c3dc8d371b3e2c546c3810481672c3c26e8d37045d00ce011807302222c72011c073003e2c3c5868b11163a034c58c878d1629007e039801f1636240c02e8601109e1c7c58e8b1b155a182c481899d11d2042c4a18990803f2c3c58e8b0d00e6007c01184dd05d60b5440787790dba005c66583551e6e3d2c65b8565122e18cc09482ad105e3b9405682911ca62c6473484bd030e278c09e862900661b74258865b079a26940d340339ede073c0e4885f1d4e184404f8d370ba6087c32c87b9069616fc2e3838100662c6425e8e69196e15942e9865906961ee42df85c707021d4c2768d37199601cc7a58715117602cc75d88bd0c8e050466e88a5037204ba019cd4b055e03e444e88a5134200ca0c3c073003e1b743bc8a37154e2a84242862906ae298c2bf81870845073e1558a3514c62caa0d3c3e50cf5065636e857f0a2e1c8c434885e8047203c17c862f0e3e008a00fc01f163903666cf8ccb196e036200fc195196e15945888d4d01aa19646658d37161e0abc07c84a3069601cc17583551e6e2c347a580d3113a0a2477280ad1ca62c6473481550bba12f411e88a503923dbc4da8ea71342007a0cacb11161e01cc58a8b1d01a71de431980d30062097a069c9170ef22b540ca878b108e1232067c5ff0f2d032e58d860b043e1d4c17640a38e0a012a039cb1900e62c4a050cb15052e2c4436986b109be017c0a6817d035e0b940cc4073819e3dbc73484bd00e6332c5868ee5163a240c6e58cb70aca023c02e8b151b3e028c481805d163a164442180a10f021d9c375819b129a034a051cf3703921ecc3b385af0dd6055418989b71362065c0f68437117e394c563894d0d32361c0c985cb0b8e2c3c69b85d3034e290c07687b9087611544918e5b12e2032c38487f90b020e5c2348eb101450726481805d155a2c7445988b510be0c4c4498611057a253c54b40cf80e62c3458e8165048e2c5414b87d916262c740b28247162a134c1828b0d12062ab427c85590f661c2c43780cf102602ac1f687d6811f2ab43b8808e818315943dc84e8803b367c58a8383018200743fb410b8f0218444a488e8818b2c3c40d823a8143273452a407386aa077458e89171dca3a9c58d8dcb1e9632dc2b28b191cd212f40508f3716262c340398f6f161e34dc22786590696031472985cb0b8e0e0408584dd039e2c3c26e8e69163212f465b85651a6e113c32c834b1ca6172c2e3838105aa0d547a58ccb039226c44db8b0f0d8e206c48b8ad50ee2013441f819507f62a9c55085b106ae09720e4c7b912e222944d081c30146175475785e112460ae411b827f0372072409285eb0b39073e3b388b5032a1ee44b888a51342070c05185d51d5e178449182b9046e09fc0e4859d1ece3aec47182ff0c7e049466581b882173a9c7348b19097a372c2b28d37089e19641a581dd01422c4c58680c51ca6172c2e38381161e01cc7b78f3706aa3b9458e8f4b1a9a0abc0aa88b5032a1ee44b884fd021506563e3820082ab2c4458c86d302fa0a5c3588b1d0e16280417085d70c120662062cb0f16322c7448b80c502aa08cc101403d92863aec01e4073961a02845898f37163212f47348b1b05aa0d540ee8ee5163a3a9c6e58f4b196e159418284b107da00841328ebb161e34dc2e9881b09ba1b1c32c834b02aa394c2e585c7070206543dc8971114a26840e185d50bc2332c03988b5116628ac51188930ea6087c20484ed111618fc2d082ff0372238c11b81ce80e72c6c0508b130962077458c8b0d04ca2c3c363815519963d2c1aa8f371dca3a9c73484bd1b9615942e986590696394c2e585c707022c740ca87b912e2) (ReplayFast.packedGroup 6 0x1dc429e8f6f1dca3d2c1c384171356003445088b510be394c0fb80e7004e13b400180ea801b3d2c00d800b003e2c6458e8b13026e0d547728f37122e1f1c0598ea71cd212f458885651a9a035432c8d87009e372c2d385c7070219244b88d910a7a0e1c20b89ab0272070c2ea85e11b3a369c58782110536031c13581b70f6e0fbc0068809011a206c16a8ebb1a6e12dc7b7870b14020b7c21c8ccb0432187c020402b82161c64291820f0b4a1d9c2eb802a809f006c0058b19161e2c7458987c7122e2c4414d84df00be1dc43db80170c661b4412f804f1626006c005801f16322c7448b87c701663a9c73484bd0aca2c446a680d50cb2361c324834b015a394c2df85c70702332c00b8d91026e0fbc1aa82d51d7634dc79b853d054a12dc7b78ee50f6e3d2c00683870422023440484170a9236742aa8da7114a26840e185d50bc201045178059097e0c32027c7190b4a1c94015858d0a5a07dc18540419ca632dc15783551e6e007c7a589450f0a248c013816b024a13bc4bd401f8016006c281851d0a32143428f8b190f6e15a42b78b1d16262c3c16a881b02a201ec00f8b15003a0a5c0208b15052e052c064806e808301044f18a8d152201b442f85ff0c22033c027809f0d2a0b1c3fa842b0e2e02644f5406d963a278c4f083130d8e2c5414b881b0e1603cc24c81c7009e015c40d86c50b62018c4148661042e11bc4dc4041961e006c58c801f003a1b1c58e8b15122e0a5c00585030a1a14640a8807b16260b542b785690f6e147c28e82bb00da22dc45a88b3112600d40d1862d0c22027c10582c70bae06643fa805b01320c641ec83d505461eac02083b280db2c6400d85030a1a14640a8807b1cd212f42b98b13003e007458e8cb70aca34dc22786590696147c5878b15122e002c14b80711ca603e42e384dd0d8e1ee46cf83551e6e206c16a8ee50ade15a47b78f4b0ece21ec21b84470b7a26c44db8a63098621144f8843b1996231446e84c701da1a5423681b9113a369c13c88a51d7626d46c389450f0a248c3a8863f05fe036c7618eaf1d623a9c4bd80b102e5015e0fb8611019e027c34a81fd0e2d013e13185d709e61c72020c0b90fd500d645b8b190576217c185814f08c2088c174822708de107c1c6843500aa00d41ea80f100f2025430e401f82a20d5400d85031632143428c807b1e6e32dc2b28d37089e19641a58b13161e206c005857305aa3b9458e84bd1cd23dbc28e8f4b122e2b543e380b31d4e007c36384dd0222372c02089e113c604240fb831310be394c66586c50b6203cc38580f901da018c2e284ad10520f3424c85c70946013c1228a510766071c1c08971083e0f7433088a50232268407f809f11aa3aec173863f14020bfc6a580db0f321a02020cb0f003615cc00f86c7163a2c4c3e389170ee2054440d800b05aa15bc2b48b190a32188c1c58aa71542217c3b38437136226dc45484c30c52231446e80070d2a11b430e86e9078a07d200fcb1300362c743e3891701660544587881b00160b5458c85190a3a140c588805f09be0a6c02b89e113c607dc189837710be16c438580f3105228040278499083e10fc0ff801f039a098c023804080af2c4414d8b1900be2c4c00d8b1d0f8e245c059800b161e0b543db851f0a3a140c02b806d009e0f6438587ab1166217c435837706160234372405796220a6c58c84df00be006c58e8b130f8e2b5448b85030a1a14640a8807b161e002c3db82bb0266015c45b88b310be094c1bb81a506160b9c2eb814f0375015e65b85651a6e113c32c8d4d055e28bc4a984a316322c4426f815100ae131c589877100362c743118aa71d7615cc3e3891701663a9c25b83550a06143428c807b1e6e0d2c5878ee50ade15a47348f6f00163d2c38581550ece36742aa89b71b4e0a242ee8ccb070212943c2857910fa057419e8a5104f2039c521824e82bb18fc17f80db1d863abc49186e3015a05ca0a8cb13161e206c00d8b1d163215cc4e68aab018a29243498137003a1b1c08f84370bda22cc3868893019e163a0a5cb15052e207c0a585d7095d050654f8ac715390026537800882072c4c40d86c71d9e3b4406e897512de000c1b78035033e040c10f84c30659042e588829b0f6e1c6413580ef0bad02ee4ce82be80e3002c00d853d16320fbc03d86c705aa206c58e89a31142191411985bb149e01c406980bb0de2187c18a8767062605c434a846f09c20f64467847f02a2044c1b883170cae0d9c21a81c70c1610fc0f140f98b9616fc6e581110e0503b66c38d9081d7048c06e81b70b49037640d87e70352107c2db882881a72c744d1835a80572c441ec802b0355030631881de8017002c58d8b1312060c7205ec0ad1ca502ce55681971001026e12b8b1c80e700c45884065996e08b202bc37f0361002e589800a805b206c4ce80ca80172c6c00d802d163200740058b1d133a23fc6658ee50ae63dbc2b28d870326182c2598dcb1d4a2ab42088177018225c475d82890bba0e04032885b00ae2c3a032c02d163626746658e691b0e372c6cf8ea51e963cdc1aa8b0f1a6e17dc07689230272037202bc9cd0d8e2924377856c803b2c5414b8b110da61ac40f7817d037d002e58d8b1d133a23fc0058abd161e206c3638a490195002e58d8ccb163a267447f8ee5163215946c3819303a2)))) (q (q (ReplayFast.packedGroup 6 0x15fc42f8b19116e22cc52685ff0c5a1e0400680cd161a0d6454e809f052e2a840218b1100160f6445489b705de0f9c0b782dd01fd010e3d5833100861484289806908fe08a43ea88c88087010c0b0850f01f60aea043c00b16362c741838b1d001604340588b11161a0a6c58a82071632017c26f8553029a06cc38780a1010e0732059cb15162207bc115404f91c6117c02740b18016275c0058b1d16362c3c535887b0c1a22cc06640ad80161afc4ce831304961ffa019cb1b11fe006c4ce881b0d8e182c3a185b7089617240ab85290cda00cc0ea868703ca217c4db8526806716dc2e48157006502a640d868d0dea057c0cf4099887a10b204bc99d1639013e027806d01e9025658a8207052a270203dcebb1d8501e675389388017002c58640359d7600d2038c3d9015101be588817d01dd01b67b380d080b3397438440579ede2502027cf6f057101067b7859e806b14c41be402b87020df2014c9530945009e07b8b0c804b044c586401f809e2c7200ec18f0f59006e5268096801b1e04308400b8036003458a8553003a2c6400582070f6e007c0518387081d007600d800d162a007c0058f4b0aca3dbc58c87b7163a245c0158f3716260d54507801d052e3aec7728b0f1a6e174c26e86c71036013c32c8e53069603e40148dcb004a27844f18a910626332c01a8a1f10be087c3a985fb0c22009c0cf809f1d4e0014105899d0b5a062415f8112806b003400d802b16322c4c00f8b1d003a2c5458786c70ba600946658a8d13c2278c1898a910aca00a46e586590696013c72980f909ba34dc7728ebb141e0d5479b8f6f1e961ecc0798ea7004e12b432685fc804f32dc2b287b912e229441228443004d0096006856500362c64005801f163a00ac589801d07de2c542a982070b26174c3dc80291b9625c432c834b161e013c72980f909ba34dc77283871d760a5c48b87b71ede00d445a88b31126361c02b862d0bf61844665809f0f5e221c41b820b1a96175c0e0819901b201040128ea70176085202bc00d1b3e006c58c800b003e2c740158b13003a0fbc58a8553040e164c2e98d871b22369c01a88b70aca1ee40148dcb12e219641a58b0f009e394c07c8ee5070e3aec1aa82d50a7a3cdc3db8f6f1e96217c1c6884b0192040c753859b02b6009a01acb19097a006c005801f163a00ac1f7800d162a154c589801d040e164c7348cb70aca174c32c834b161e013c72980f90b8e1ee40148dcb12e222944da86c709ba34dc77283871d760d5479b89170f6e3dbc6cf8f4b0ece21ec22389b1136e298c21d80ed1b4e231c4918751038617542f0816b12f616046c3813b128a21d407483988053007c00d800d162a154c58c802b1626002c58e801d052e11d41f78207161e206c3638a0f05aa14f400b86330ef223ec409802913c62a3401a885f0bfe18440678563013e1a5441b87f508fe1c5c11f823500b100d65898b0f10362c5414b870b00ca015a014c01b001600ac58c8b13003e2c74006801d07de2c542a982070b2634dc2b285d30f72367c6658d87020a283c14b801710260aec58786c70ef2206c47d863308ea19641a5804f1ca603e477283871d760d5416a853d1e6e245c3db8f6f1e9600a445b803501be17ec30881e7013e352c10580d90332016c0818319004e0f640de8ea6806b22dc36383ef0a7a2c542a98035032a0f243bd40299632006c0068b15141e002c58e801d0aa6081c14b801710260aec31983ef161e013c16a870b0eae03cc28b89f1079a00a41934065961e1b1c36285b10e561c442a086951295016608b88548057006c58c8b1d001a273400e8b0f14921b1c08f89f70dde29bc4598b131556206c3498893019e217c587839f0d12058c0ed400d803e002c00d8b190f6e0034200830509a600ac58e8137162500ae29e804b0962028c0f9880b11ba0e1c063840f08720234332400d80363b9458e85651ede2c4c25b800d0222372c48b87c7026e02cc7538b0f1a6e174c26e8659069600ac6a582af12a6128c4b882891b0e0e9c463804f1d76332c020cf4b06aa3cdc2ee83811cd204e40e185d50bc2007c65b8e531246009c0b58125028500ae2b2800d00362c6400587b7003e2c745898137122e1dc429e82d50056174c32c834b161e0fbc1aa87c701663a9c79b81111b963dbc7728f4b00be137c0f88ebb1ca6172c6c3864912e201041078363091e0c3c081802680831c6414d8b0f0d8e206c00487c7022207a428380c90bae0a441c6812d029203cc155869503ae1d1c0ed8541148619341ca402b8036002c00f8b19163a2c4c09b83550f8e245c0598ea71e6e39a429e800d0222372c25b8f6f1dca12f47a58565070e105c75d8d9d199600ac6a581010cb220ac3b789710b8e0e045878d3709ba01944d58da70272070c2ea85e11b0e0104027c1090ec500ae00d800b003e2c6458e800d1626245c29e8137070e105c6658d9d1d760d543e380b31d4e3cdc73481111b9612dc7b78ee5097a3d2c65b8565161e34dc2e980ed03e21964415876f0aaa26ac72985c7114a04fc491802702723abc0928159037225ec2c08d87024d003600d800b003e2c6458e87b71622017c14d8917009e00ac2b280d50cb2361c324804f1b9625c42d38d910036002c00f8b19163a2c4c09b83ef06aa0b5475d8b0f122e1f1c0598ea71e6e) (q (ReplayFast.packedGroup 6 0x199c3fe40718aa60fbc20f8a0f00921e9415d84e1061e066418a86fa80170fbc363853d05aa002c038816911ba109c3a184c311d501c61f786c7001613b446e83470986059a018cd4b16222c3c69b84dd005e08da013ca4f004e00c200ccd9f162a352c5878d37004a26a400c403180622c6a037cb1d114200e4438805080d7041c0304063963a1f1c4ce83130499018601f836f121100b658d88ff0059017e587868d09fd016e36b804880a31b1c52783ef0c2e014451a4053825620540f2405189c20122021c0351272010a024c7d713e1011e1aa8f4b083215d42ea804f05fe3aec31f4043839602c201bcb1d0626034a019c5ef0ec618e431d81f6806326641c7402f999626a2013c251161d00963c98d4b16222c3c69b84dd135224ba00bcd4b1a6e26a45888b0f09ba2c5425b8d9d0b02361c4a24013922e0612006c8cb1172149a005c47108e60d1c52840018002002c589800d0ae6043458e400d80160034589810d1639003600b8b130002004c0058b19022a2c4458e87c707ee0b5429e84b10f6e012c0518b0f10160e1c35f89d70a66003404c4017962a004c00083f7040e14f400b818d03160b0435140178002012c58c401380262c4c005810d1639004e00085730026060c1df8b1880272c4c58d8097155a2c4c5878b1b163a006c47f8b110d8e206c0058a6b0c16000447481770196258c5218a230066149c17680a905de0294112400d949229ac42f8338800f18dc331400180022c4a002c63f039612cc03c40018016001c58e8633021a0014088876b15be1f1c588800d161e1b4435f801704be296418d8b0d038a00c45218b190182011c02f87ff07621efc04d80f30a5a0a44000887f1462162c1ec82ef088a13844fa88d512e6090c1c38719004e1f4a006c7c7001622d445987ff161d00160038779163a001c587800b000a276c4898b19161a0434059802e800b002c58e810d005e14f416a8007161e1b4440788fb0c66001448c87bf10be019403980c0800b2c340038b0f0da2203c58e88fb053e005c58a8b1900160434002803100be003458e8007000a002c319810d10be17fc23c809f012900363b380c107b2182441189f500c20034243819b07620004518871909c2004c3e48042800b002c0038b0f0da22c445358025163a001c01b8b0f163200bc16a800b021a14f400289a50b161b4440788fb162220bc31982ad05220a7c00b885f12fe17fc23c85fb013e1fd402486470cde1cfc33d819f159221e44b6895a809322dc587802f000e2c740058633101e23842058a52804b28c44eb400580162c445358b0d0da2203c47d829f002e043458a8633040e03cc09a885f07b2068c2ff84790bf619740a9809f13ea03f4031805b0236047422487fd033e0014012888b00fe12ec25f85f2805f001c58786d1101e2c7447d8017163218cc0058b1b0c1614244ce88ff0d4e0af400d85b70b621ef4148816f07b226dc0f28a5f094e290c4ed83b1005e17ec04f89f51176018c58884490e8a05d40d6819e808f002c00386d1163a217c4fe8a43063618cc4078b1b0c1614244ce88ff0d4e12242d883d9136e26c424381e5162219c44114037800e2c74005817e801b18cc2ff891908f1001e58e8037122a22cc3b3800b161a01c4588829b018a00dc0008087163a043400383870e3201ac1ec845b1405001e0438b1d161a00340058adf021a01c405d80c5006e000448a88b3161e2fcc3b9887f1632299c52f853d05aa2c44024856f0ad21d9c1ec805100ea098c38c8a4d1176011c04f895512560ebc44b83ad000e0f141e08b290a322112028c00b122a22cc3b383d914062c4414d845b00d501260438b1d161a00340058adf021a01c405d80c5006e000448a88b317e61dcc43f8b190a7a0b54588876707b201440be818100ea1c642eb83630986023402488bb013e011c4aa8897075a0ee41e482a500a6230a028c00b122a22cc3b383d914062c4414d845b00d500de58e800b021a021c5868b1900e200343e38b0f0ffe068401b806f058100de0438b1d0016043403880bb161e00343e387ff03421afc42f831306ee02b458c853d05aa2c4401b80a713fa03cc261858b093201440be826301a2033a028c00b018a2c3c58e800d0f8e0ddc0868071010e2c3405d8b110d7e217c16a89fd09860a6c028806a806f002c58e810d010e2c340628b19001a1f1c58786bf10be0c4c05d87ff00e213840fd81a1015a2fcc1bb853d05aa2c44005862713fa03cc261858b093205841d9803702fa033c06380d0806f14f416a8b11053601f417a80c905761ff419380370169034602388bb0e15033e3fe830f00750126495804881930844063826a818b2c74005800d0f8e2c3c35f885f018a276443d40c5963a00343e3800b161e1afc42f8377131902ee5868071163a002c00687c7161e031435f87bf00162c3c52486bf138a217c3b383d9049d02e63fe830f0582165a038c00b13ae003458e800b14d61f1c58786bf0d8e217c5184043861e01c2006cb19161a002c58e810d010e02cc0058b1d021a275c587804314d60d9443d885f001a027c04a40b38f6e02ca009c29502fa051c24d801281631754050c2ff009d010e0058b11161e2c740bd80871622002c5878b1d01ae0b54086853d162a081c40d86c714d6275c1b28ad1122e1c4c5188a39094e) (ReplayFast.packedGroup 6 0x148c42f86670346184c3fe8865090600ec28e82c100ee09ca00ccb0f000e275c0098b1500222c6c1e5800f16222c3458c8a6b000a002419c4013800e2c7458c800b001e2c4453589d7161e1b1c2bf83650d6a001400988b7116a22cc42f80cd03462c6c1e5853700e5004e58e8b19001e2c440038b0f0d6a29ac4eb86c7000a21ec2b9830500262c7400389d7000a002c587800f162229ac43d83f716320c14363857f0d6a0f2c29b806880272c3403e85de80172c3c0078b11000e07ac5558a6b13ae2c743638a4908b224943c0875c800f001c1e58b1b003e3d2c00583551e6e3b9400383cb163612cc58c84bd04262c7473485c71d4a372c0078d4b1a6e07645888b0f09ba0644331802f005225c400c8a4f1ca622944d085750baa17842618005161a00e400d8a1f1006004a00fcb15100627844f1806280370fbc2a987d707962c6c4858b3f0e7214dc19f819d009200343f04019801e2c44587800707962c6c58e86c7155a00b2009ce691a9634dc0ec8b11161e13740c88663005e00a44b88e53114a26842598f4b1dca00c433f8939120e0bfc471806d008209fc02b8f630cee01ec39a400b963a001c1e58b1b161e006c0078b110d8e242c556858b007227345248081036a047c34986ef116629bc44981410c162c3c58d823102ee257c1248012800f001c2618b0d1632001458e8b0f149e0fbc0048aad001622dc45a88b30a46287c3aa88931006088458a80930a6e0aec00f400b800e2c3c5278b1d000a2c645868009098600641f785530fae14dc15d800b001a1d5400f4019962a0064401401f8eca0caa006c537052e0fbc05f8353069e027419f8079061d002e29b855307de02fc024870b0f21002652483ef00c2293c26180bf163614f416a88c30bc6222c237841f05ae02441d48067076e08143fa400780162c5458e8009116a001c3e38830801700142a98b1d001222d445088b71632003c5888b0f0d8e0fbc00a87d70a6e002c15d857b0df60cac0fb803f0346107c3d281988017154c1f787d70f960122004c039001e2c4421b8019000f2c74007800d000e22d44598b1516222c3c3e384da800f00340028b190072372c0078b11086e2c3c3638a351cd2298c58a8b1b096e367475384bd1e96084c66580070eb625c401288c709d63aec58e8b11001227341aa8f3713c6278425b8ee51a962c3c69b802509ba002c01b88c7134215d42ea85e10c7e0bfc471806d008209fc02b8f630cee1cd476189390cfe007c729400d800a2c6458d87b7161a00e458e800f1622083458786c705aa003445b88a10df214dc038400d800a0fbc2a98b190fae003c5888b0f0d8e2c3458e8917017e00e451a84e10a6e00344f8879100ea1be201cc03902ca2c3458c80050ae60c1400a80a30096062c20e80390802200c58a85530e9a1f5c14b809d05ae1fd200ac88f0596005201cc005163200d658d87b70ae6028c1c383fc804f3d2c1aa804e80332c740cb899d07bd0016109800f1a9634dc0ec8b11161e13740c88b1d000a2c6c04780af005e367c497816d1b9608dc275801b0d8e245c02e84b3155a3a940868f4b1dca0d5458c84bd00322c740868b19000a2c6c0478b15155a245c27c8b0d0a6e02fc00b81650ab100660908f370032278401a8e531142009c01c899912ee293c47986af00be26c44db8a6300a500d6772804680331d8c7298e69083219fc2ba89390baa241c050401787da134c58e87d700921e441ec8739133e0072009c2f309f500160078b11000a2c7448b8b150ee21ae405b8ccb011e3a9c0098f37096e36740868355163212f47a58dcb04263b946a58b0f1a6e13740ec81910cc61d6c4b88017001e2c4458786c713c6278458e84b11442108c34a8082802f009446384eb002e39a402c893b0085001658e835505aa2c6425e89171b96084c772800f16222c3c3638045009a003c1098dcb163212f458e810d06aa01145878b110d8e048479b8d4b1a6e076426e81911e963b943b8877d0f0202bc42f8971199600642758e690af200d44f08004806b39a458e8b110d8e048479b810d1e96245c77287630112394c33f810f006a175402782ff007a1d9a026c13d1cd2171c665804d13c2278c03f80090d722b542a38aa710361f1c1898847040203cc280817900ca16c432588a9048219ea03fcdcb001e2c4458784dd1a9634dc0ec81910cc6332c4d4802912e22c6425e82130b8e2c7436381211e6e04347a58ee5003215e4002403783b2064433189a9005225c445280371ca5010e4d08042800b3aec002867f006e394a002c10f006a0014058404d96222c3c26e8d4b1a6e07640c88663135200a44b886c702423cdc0868f4b0ec6013417e8e5300323a9c452867f0272010a022cb0f05aa2c6458e810d122e0c1426984b107da022c03f8b0d010e0a5c18f80bf060a0b54258808b07da0f3c269800f16221b1c1e58b1d122e08245e68275104209ec29b80c30092107c2a18559064a1ba451086950089021e29b80c3148e012203fc30505aa12c40458b1d021a0fb42698917139a2aac2ac8537009101f658d8aad133a14bc01680e301ca12e41944079883e1e92022c045066501d6187834d0b1101861e884bf0ad20382006cb0d052e003c5888b0f0d8e2c744508a4f163214dc02881070f2201841ec8747001a0a0a039c53d0ef6))) (q (ReplayFast.packedGroup 4 0x130c2458a3513c6217c0d1860303320f4c37d400b80062c5458c8b0d0a6e154c1038297017e0fb418284d30ae6008404980ab05ae0aec02a87f5035e02740514007800e00145878b1d00062c3458c8b1b07962c5410682d5122e14dc2a980bf07de283c15d800b0c6600443c888330df10046024841f170600343d286fb0171002e58e800f1622001429b8b0d017e1de4450803300a21fbc2728790800f2c6401a8003963a0014001891700ba213c4f0879f10a606f4476894f0435000e58e80050ef22c3c0078b11161a02fc58a8b190a6e245c3078007027a000c4f288b1146e2b3c55386330522008c15681308007003c6a580051a6e2c4458784dd163a332c5868b19097a3a9c58a8b1b122e183c3bc80bf0a6e001c16a8e690016084c2ee813d1e6e20343618ee51d7600ac2ea802705fe18fc7678ed112d600442a3863302520374156882f000601ac314867909d900461e589170ef21b5c51b87d713c2278c15d812314a21e7c01f87910d4220cc195400b935207640c88663005204bc4d080bd1149001e58e8917000e2c6c55684f90dae005a003c4d3060a0fb425882d50186022c2a3805a800b2c64005800f1622001c5358b1d13ae2c3c363857f06ca1ad40028ad100262c543b880110d56188c5868b1b0a8e0f2c16a8019116e) (q (ReplayFast.packedGroup 3 0x21445b84ab0c1a10541e58b15163229ac1b281450a6e121c0d180730219001e5878b15001e2c4458e80030d6a2c641e582d5000a14dc4eb86dd0ef212c400e83e511020fb4204888a8007001458e800f16222c3c406800305f218ec31c800710622c74587800f1622001440682f90c7618e426d88b303ee2c343618b1b07962c6400480351465001e0078b11161e2c740028003101a0be431d86390401000e58a8b1d000a2c640038b0d017e000c3c883d91099000e58c8b15163a003c5888005161e14dc0018a0f0576002c0038553161a02fc03783ef155a1b0c024841f033a13845c1800d0f4a0c0412c8755002a) (ReplayFast.packedGroup 1 0x162600040078b11163a00140888003000a001c2c18b1a800f2c3c58e80050006275c0078b11000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080800008040000000000060000000000000a0044020000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080800008040000000000060000000000000a0044020000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080800008040000000000060000000000000a0044020000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 77, 86, 90, 101, 103, 157, 158, 206, 215, 235, 243, 250] 0x4080800008040000000000060000000000000a0044020000810100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1322240c809)) (.fork (leaf 0x110197) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x13583a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee5d53a8)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10615d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39857) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x122894)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e639471863)) (.fork (leaf 0x1e61d439863) (leaf 0x126645488))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1aa25449815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1288a0)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x104a07) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021c434851) (leaf 0x13a844))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbd5732e4)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x16625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2781f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee19c2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb4561234)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11018f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeb5cf252)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdfdb836e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61ec39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4d82302)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x640a813024043084)) (.fork (leaf 0x115195) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a23346588d)) (.fork (leaf 0xf21642b849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722644a889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xca58d240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac3184b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1c61ac33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1df)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba56d236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023fc70881)) (.fork (leaf 0x1a22c448889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf05d9256)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0xbe15c2781f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x20220430841) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf85e925a)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746688d)) (.fork (leaf 0xc21742a81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc39867) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x10a163) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbf57723a)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021842e851) (leaf 0x106605262))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb6565234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a2334658c5)) (.fork (leaf 0xc21642b819) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d239c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xf61bc3686b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623c45883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb956b236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12b826)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee1cc33857) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429813) (leaf 0x129822)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c48821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12681c)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e88c)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xf21642a849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x115623444))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394668c5)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe65c5250)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021f43685d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11d80a)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x13a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021842f821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c54869)) (.fork (leaf 0x106a0b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x138840))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5563234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21642b819) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xf61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe45c1380)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1021c436851) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x3543a85d0ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x20238460881)) (.fork (leaf 0x12e25449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf15db256)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(low h 85 [86, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466851)) (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb355f2bc)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea5cd252)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdf5b736c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc3d802fe)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728e3)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744680d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44486))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021842c821) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11b806)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeddd43a6)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c62ac51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758730c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x18620c21803)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f125c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120810)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1b435863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe61ac33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xeedd63aa)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe7dc838e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844f891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x2022043f87d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x11e80c)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121892)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1c61cc35863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021c428831) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbdd742e6)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c828)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0x10aa13) (leaf 0x105603262))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105145) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb4d62234)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x11318f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da334658c5)) (.fork (leaf 0x1b21642b849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcad8e240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1141df)) (.fork (leaf 0x1021c436869) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbbd702de)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x340580a012223846010) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1be17c2b84f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd259d338)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb2d5e2ba)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744c821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10114b) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1e61dc39853) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc357f2fc)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c668cb)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe6dc638a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xf61d439853) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbfd782ee)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021842c851) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43a839) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd55a3344)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6d66234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xeddd4254)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1662ac51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da344668cb)) (.fork (leaf 0x1b21842c857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439855) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61b435863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb9d6c236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc78881)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12689c)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3346288d)) (.fork (leaf 0x1b21642a849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8c5)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe65c5388)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x103163) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11d88a)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1021842e859) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021e43b839) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2342)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5d64234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xea1cc2a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61bc35863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3345686d)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c436831) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbcd722e2)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5)) (.fork (leaf 0x16625449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x1be17c2b81f) (leaf 0x131832))) (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x10616d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11a804)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xeadce252)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4581300)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2402803004003004)) (.fork (leaf 0x10e195) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf5de4258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0x10218428821) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb7d68236)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee5d5254)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c62cc51883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc7d8830e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x10d197) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x65c73042c9924a248c4fa42c788562782162c9a3133e27d2161c7b113bd0b062818a4709f10afe48e89e4857b275c3cb862085771f744f142b9847e13fa15bc74b0d010ad64ee84c104f50ace394872d13e90ac611f8504832f39740cb8e5e855f1d5c3aa8168855b275c3cb861e85571c6c545871c854b276c37a8a8b0de50a064eb879705010a8e3ee898911dd0a863d8877e853f278414e8a5707050a761c389e0852327cc0cb853e850713f44f4428193ae22b430f427f931e25ca13ec9dd0d461c6a13dc20713b909e647188e502d109de31189d684e7149c27c4271917622fc4fa426190e60982136c8a7113e27d2130c877030d097e31389d684bb1a8c472868084b727743928a890e3d0966091812502e5095e27c825187520e9c0aa424f851e28c4145424d9cfe3a3a0e5c1cb199d091e0e58ccc848b072c66542438396332211cc1cb198d067e0cf8bde8457067c5ee4229833e2f6a112c19f17b1088e0cf8bd6830306045e8422183022f3a10ec1811799086e0c08bca841b06045e441af835e2ec2100c1af175d07fe0d78bac83fb06bc5d541fb835e2ea20fcc00b174107260e48b4c83ef07245a541f583922d220f9c1c9168d06d60da8b26837b06f458b41f1837a2c520e1c1c3161106b60e18b06834f2be40d381ad15d507b60d38ae683d727442f6418393a6060a0b2c9cf02c907a64ec80ab085204520f3c6a10e45076e4f084b906920dfa0ecc6610cc627d20ebc7d9124e23ca0eac18b0bbe174a0e9c11913b107466738ce9039f0d2c4f041cb9986000466241c5840627720ddcb1f164206e62f589e2835f2e940c68ba683032f145e3817f82fe1a940c089e482ff05fc4ee41ab976628b45da419f97a606445ea419b97222e3c5b28a2716cd002e5a9800b038e07245c5819b167a2d345af800b039206d45c5819b171a2dcc5ba8b6516ce2d6c5a581cb1671066e5be8b7b165e2874598400b839e07440e48b4f038e2d040e28b2d037a2c740dd819f035606bc0dc819b00163a347458aac8017002c55d419b83362b220dcc1b915a506be0d78ae0835706ac578419f833e2c020ddc1bb161d07465a98b62839f07240e381b516ee2de45b28b6716a62d7c5a68b3f03972c9c58f8a151641069e0d38ad503122b5a0d3c1a715b107265a1818f1689071e0da81c5165506d60e381c9036a06b40d38afb15fa2bd45748aeb15ca2b640718ad68393070c58541c7837a2c620e2c1c5038606ec58641c5837a2c6a0e1cb0300062c120decb1103162c4a0ddc19f036a2bfa0cfc1ab033e2bba0d5c1af03562b7a0d7c1b9035e2b420dcc1b903763a2c7448aaa8377002c55c41b983362b1a0dac19f035a2bb20cfc1ab033e2b720d5c1af03562b3a0d7c1af036a3a247438aa8836b002c55b41af83362b120d6c19f034e2b6a0cfc1ab033e2b320d5c1ab035a3a1c7428aa6835b002c55a41ab83362b0a0d3c19f1596069c0d58e831d022a8a0d5c00b1561069e0cd8abe833f067c0d38e851d062a920d3c00b1565067e560819b93a62af2005c9cf155d00260048a73001506660048a710015065e0048a6f001506560048a6d0015064e0048a670015001e0048a53001500160028a05000d06460028a03000d063e0028a01000d000e00289ff000d000600089fd0005063600089fb0005062e00089f90005062600089f70005061e4ea89d113e105ce4e989cf13dd05a64e889d513d905564e789d313d5054e4de800a82a326ec005414f935e002a0a6c9ad0015052e4af800a8293233c005413f8ffa001a09dc7f9000d04e63f88006826f1fbc00341358fd6001a099c7c9000504c63e38002825b1acc00341298d5e001a093c6ab000d04863548006822319fc001410d8cee000a085c675000504263398002820f183400341058c16001a081c605000d0406301800681fb174400140fb8b9e000a07cc5cd000503de2e4800681eb171c00340f38b86001a078c5c1000d03be2df800681d316f400340e78b6e001a072c5890005038e2c1800281c3001c2c0800481bf001c2bf800481bb001c2be800481b7001c2bd800481b3001c2bc800481af001c2bb800481ab000c2ba800081a7000c2b9800081a3000c2b58000819f156400440cd8a7a0022065c5390011032626980088183133400440bf8876002205ec437001102ee1af800481730d7400240b786b6001205ac357000902ce1aa800481630d4c00240af86a2001204ec34f0009026e1a6800481330c74000409786360002049c3190001024618b8000811f0c4c004408b83360012044c195000902160c9800481070644002407f831e001203ec18d000901ee0c5800480f306240024077829e000203ac14b000101ce0a4800080e30304002406f817e0012036c0bd000901ae05d800480d302e40024067816e0012032c0b50009018e059800480c302c4002405f815e001202ec0730009016e0388004808f01b4002404380d6001201dc069000900ce033800480630194002402f80620002016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a4040431982e20c7a18bc923124a0c6418b42fd85fa275a12ec18d04b911ce39a822d17222e3c32f865b078604f44eb44718e9a075212fc3f514360fba0f0c9d70c4229fc12f41df93b6077c51581e088df1dfc4ef40c3831e030a236c50113d111ae27c89e888d311a44f244658e422772231c72313b9118637e89da88bf00043e54195832a258222ec91913c9116e48d89e488b300143ff4457922e279222ac91f13c9114e30f89d6888b18844eb44418f02277a21fc77d13bd10f642589e2830705fc0c1432580020c9221dc0ad13aa17f221cc84913c510de0c6815681db03b44eb4035831200d21b0c00506c110d623989e4886711c44f24205840a27720f2c1e513b510be0ef89da83c7078c4ed442d893a279a215c4a113cd109e24f89e6883b063434043818702278220dc4a513cd106637c89da882f1bec4ed4199833226e21c4c38913c10dfe1bf89e0882b25c44f4441392ee27a2200c97313d1045e08b89d8822b04544ec43ff89f627a21fec64d13b10fee0c585d287f319444ec43e38efe277a0ffc77b13bd0026004856083eb251c1aa88ee808301042cf89da838707fc0fa8b9917362e445c7819b07c607d45cc819b171e2e445cd865b16fa2e045b58b5303850f8e4eb812b16f62e045b58b53038507d60fa83e307f207d45a981c316da2d540f9839f037607c40d683b303da2b8c5048ae487f307d45b38b6b16a6070a1f1cb6516d62d4c0e143e199320d3c64b43dd93be1df454787808073277c3cb803883bb07744ed43d786c60d940aa41ab93ca14c44f2817d03550af64eb859905790f564488a9b112d0f4e60c872f1835046e08d89d883cf277439381e68243277412d81210e56061a1d9c3b315ed0e961d28e5287a30e9472841f583ea2e1a0ddc1bb16450e7e1cf8b32879f02ac1828284879b1c744ee43cb9b1621e46c643c9858210bc3238116878f22b401d8893100605a21e2c32711250f0e39d8235030e00140b943c199520b0465343bf98f6315c62f43bd8f621dea1ddc4c313c10ee61a484728417082c4ee43b790ea21c44fa427384e627a21dac0ab0a620a121c2c29305190c2e2c8881c8583277c160830b0f6a2772160c7b913b107e616089e880a7014c4f041c782c60c320dac9db02c60b940ee40f581de03d440d41af870a27820d5c4c706bd067e0c4858a82c7058c34a89da830334e41cd8d3a801706ac1da819f030206f45e181af00162d4c0da8b5b03f2066c5b7400b83f2066c0e38b731712002c5d143b583662fb20d5cc0318020ed45f781ab17e10ed60de8bbf044208ac100c1b317d506f610083b503ea2e240de81c716e90ed65cf81f5170a2dec5be8b9d172228a45c741f5837a2dc45a981c3834e2d5a0dec1a7036a2d720d3c1f5076a0edc0de81c30766069a1dbc1bb16490ed61cf8b34876727841da83b313b22bd42d38af2876b277457a805915e50ece579805715e9001e65a8007196d0ec667a800519ed0ebe68183271a090eb66dd82c71b790eae71289491c450e9672783551c9907de73781991ce1072673b80091cf1071e0da8b6103920e7c0e38b3c836b07dc1d281bb03690e961cf8b3883772c7c0dd89d7012a2c820d9cbe103662f844ef86c517c506ce4ed8be30366279a1d1c29704ce0e8604689e31152275a1cfcb2f015a2cc21cecb8f172219c43358186840f200c456858f1039080e4ee820300f6081a1c3c34306c60c921a8c35113d10e0e2c986fc86fb1a84390437b8bba174a1bcc8f3152e23d2090c9dd0602048438f43778a620dbc1bac31d06e3028c0b9436f82ea0c7a1b6c05f00c609921b5c07100d609921b4c4ff13d10d9e4ec87b10c9102be1f580af07e10d7e1a4846886bb1bdc4ed435b93c210a41acc04f06fd0d5e36289de86ab263428889e882072764325810306a719540c3423d847608f40aa4351931223544bd434f8f360b9c4ed434d93e60bdc149828a869718944eb4341852a0584135433b82f60a1219cc451089e055219ac4a9095627ca198c9e1058e0e22196c8291066061a194c9e30fba22944c48320864f279c1b389e08647278c4248a971095040e4ec864b02061922190c84513c50c7e14a828c863b0a14145807d06370a5c0b943198cda19bc4fa4317925224944918927030e199c33489f4862b38044958e02862709841f68311910a22240c3430f93c6061c2ec826110950c361328a1104d10c0e1b384a086031c6c4ee42ff93ce128c52d849c80af015c4f042b18a520ac217ec5dd0c3d0bee4ee89e1059e130415a837f04060274166c07b02e500e64ef86c10eaa1df201bc2cd0f2e277a013c80102d1009601b89d70072276c01380250051047672a85331cad0466351816880772004449402993be1e5c17d402593ce0bf40238029004a0b3c4ee402785fa00ec013802513b2046450c811c85db12e417642fd806e0b1c4eb88ad112d0bee4ef86bb0f621dfa104ca2f04110be61c189e085e7307c61a42f198d60a6c63642ed86920e2a08ec11d13b10ba64f3844309720b6a171c84d13c50b8607d810d02d10b764f3844309760b6e24d89e685b338dc0ca8e3885af38047018933126a061a08fc11f13b10b566ae8d728327371c0c98dc88597396416542d3888613e2168c78113bd0b3e4f084c107050b364ef86bb0541065e0cb8e628597)) (q (ReplayFast.packedGroup 6 0x70a020c1f7008206b22ddcd191a5916e6700893b1c05086660c8219183516de6c584111b1916d6298834907d629941fb412d93ba1a8422a812d08c516ce6f18df4865f278c3ef89cf065d16c660c873b18350c466c583111b1916be1718105064116b604f80c28b57306439a8c1a8b5333443f08cd28a6f36bc29b8db08b17140429785031b4e141c122858a8287177c0b4413d97222e3c09e814302e5167e1ab89da8b37360c6cb45919b2e369a2c6c4b90835162e2878ddb0b0a16266f385879bf2382a2c2c517075a065c25a8201059608aa2c1cc4b18bd04a6477812911ed16062c6819e81e7207407988248aff165432a834a8afb09840c387d708790ff64ec86530bee0ff22bdc9e30fba267419045798b32251c40e45778a6205f41e74575914622c41644573851228bc145414d829a27d22b8c9e90a5207e20a2c147028a27ca2b7c6cb03fd15b64c489e906aa08fc1b4456b83fe2a342204569852a05c413d45678d921b1c0b44565835205522b1c9f5059224fc47945618b22067a2afc15d0abb05e421b455b82ba067421b4559852e028c144455793c6177c4ce855593c61f74296455393ae22a42f286530f2e09da2a8c8a111560b222a7c8d711b205a22a6c7d108bd08f60aa823d02ad152e4938929030d11ee2f9847a851f1124221898b080106e60dc89d684f70a3450f828e84132774104827a8a930bd418389f288df1ebc3c5846e88d727a4294846b0a8b095412981548a871ebc3c4844085df0bbc220453f82ee10da29ec44d0896055229dc211042a05ca29cc9db05ca05740ee4537916a278a29ac8dd11be05a2297cd991afe35846b5452d93c62294190452b93ca14c40bd84688a4337846f942439bae36cc121451f9b1e36820e8c1d11b01146e6b38d808a33359c6bd44c39a7e354a258cd151a510ebe68a8d2e847308e41d744a798e2321a252cc711919122e2458c5a8947311c62d44a1988e3182111c223186906ce0d98c10893f2fd460843c18366302a1d8cbf51815086e0f884b11b2107c60e884a71af907460e884a51ad1074600384a31aa9001e00383c11a81001e00383b11a55001e0e881f10436001c66c41d183a2345a0f8c49d03e2128464f449d8936127c644449b892e127463944978916126c62e448b8916125c624448b8446122c61b434d948e1434284834c844708341118c20841b06cc1068c0c836707ec0d98bf687870b1c46343ab8e6a08b41e142b78d8e23640c686a30d160ada1d2c9b511190cce4da85ee849b14d419941858aa206120d3c1a7098506ee0d38b8103760eac5cb41fb834e07ec1268b8285b30b641d243b387660e9225bc2d9096d145e1d984b68a2b37fc70845139bfa3842288cdff1c1d143e6fe8e0e8a1737746f645079bba37aa281cdab048d14066c48d9c89ff361c6ce44fd9b12366a27dcd871b3513e66ae8d7489d7357c6b944d99a6a352a26acd371a99134e1148d208397324c0e544d1992a072a267cc6918f913366338c7c899731a463f44c9987e314a005c00b185913160058c2a89872e040fd41a78986069c5ac44c396aa2db20e4ce67039108ae73281c88443399c73542019cca39aa0dec1bd182907b60de8c12801706f40058c16838707b45fc41bd898608041158221038606f45e044c383da2ffa25fc1ed17f5072673481c8832f396c0cb43a59c960e9225bce4907490f4672383d0896b39141e842d99c420b621d9ce1f05b10eb670d83b2873f385c1cf42479b72091a122cdb70489064e6da8193075a37020c9c1931b9912c66bc84a79aca12966a884a39a7a0f0669383b183a2344a114cce30451089666f8224843b336c10e43af99ae086a0e8c007075e0ec466a81d119d50ec61d88cf8875f0ebc68341cb994a072a0fecca303f907ce65081f2847332740f84007894208e40038c9b078232aa003c00719711286642849f98de127662c849b988a125e619848b983a088e604820d83662fca0fdcb95037506ce1d581b3044608345db8b9303f506ce0d98be487572dfc126cb5516d106b657281ac83ef2b8c0d641c9849a07240fb8e748393072473e424d849a0eac0fb8e728757072473d42d985b238d41d58e2a85b30b6471f43b3876638cc1d58e2887670b6471e439f873e38c41d58e26873f0b6471d4247848e0eb46e2424783263742122c245075a370a122c1931b9d090e12183ad1b7d090e0c98dca845308a412181d119e5090e1d88d0084530ebc6874225844a08a40e88cf084530ec467f4225875e343210ec21d044a07446774225876233f210ec3af1a15086e10d821d03a233b210ec3b119f5086e1d78d088397072c10d83c11965086e0038cc083fb091c0fe83c1196107f60038cbe83e709140f983c1195d07ce0038cbc83e3090c0f883c1195907c60038cba83db07b411481c3177608720f6c1b317d106ee0dd8225043607f45dc41bb83662f9a0d6c1f3073e06ec0f881ad03da0eca244c59b0082275a224c44911b62792243ce2d077638ba0ecc0030e7607642d185ca84af27a4292825688fb27a4294825682af06340db817702ad11ee0c585d90ba511e60c585e10ba50df64ee872706f902060c5808701010ee64ef87b10ef50e1e4f285250771000600083868707276c3958382814b062c06280a5010111de3bd89de86f7062c1bd431f8316) (ReplayFast.packedGroup 6 0xec44982af064e25f42b58659024a0d5c21f87dd0cdd04964f08623024a19aa337c5f10c7519ae1fa833d02e518b64f1818d13be276c45281a9086e00ec157816912fa18b431189dd07e20f7405682e708f211c413141318262199a334c2c707a90336066863d086e06dc4ee465b9312278a324c0b3072605ca31fc5ef13c518e602a82ce8b9b02ac1f8407593be278c32d80750bde0aba03ac5cd00ea196c4f1818d09ba13b427985ef02d2055c4ee83dd0aae18ec0dc83288b9b278c4eb818d078e177419443c993be06dc0d489dd13b61e5c1ee42b593b2277402e8648824b0b044f082c713be10dc02e863d0f620c344ec8275024a0f2202ec9e113ba012c26082f900ba0ad221cc98911aa199a03ac07509da139c0b189e3131201cc33488d50fba23c204ac79702ba276a03ac65b09ba13b427384f300ea25bc04a807311aa19a204ac9df012a15ac21c81b700ee0d5c4ee83bd0c5e276221cc60f153a279204ac18d13b6025417383dd02ae277204ac9e3012a17bc2ab8168812b098c0dc8328811f1e442f4845280eb196c26e84ed09e617344f18075064e2294449407593c622944ef865b13c601d42f782ae80eb01d403984ed09e618e44ef84f309da01d403980770c1e279426e863d07ba1e6c131816d13be0f743cb89d7012a278c21c8965011d10e633184388c73055c4ee45cd93b606a42e6815d13b5173621b863f13c6277c2e685ef055d17364f188a513b606a421b85cd0c720b9c1ee862d13b918fe0bd89e48c73278c131826900fa26243318439037302540dc45cd93c606342f7855702d103261ee80c8851b17340018172819b18f4064c62d13b901d64f184ed09ce13cc03a8437036e0d5c4ee863f0192278c4ef865b0bde0aba064c98912f9023e4c4897c80eb19ac32d89e313be15042a384e709e601d4337896d134615ac1608285051a02ac1ef89d90f621ebc4ee808f114e227c164408f819a278426086390cda023c05f80c88cdf278c4ef898912fa17bc15740c9819227ca336c331112d19ae27684e70cd317444f0463f93be25b42b583bd0c7d199e4788a8511ed198e444854b0cc3000c20581728cb720044f188a5112519660ad8295061905e60bc84688caf1f9c22f4651931625f2327c28d14320a221e4c049079119360ae82e504c5192e45688928c93015417d454d90021532321c357085518fe31789d88c7b277c3a7878f07b918ee17582628c5f0b0431746398582082c3d8862f13b118d64ef815713ba18c635d82a08c5f02ac142462d80e6055a315c305038918a60ab89dc8c4f0cc41ea428193ae16641404623934e188a312c8d5134e25f2311c60f13c916f6018820a846b056c0b584368277269c4be40f3904a03cc09d8186845b306460d822d046a05ca2cec42901560faa1a9c5bd097e06f46148c270ba6127a0eec65306a5020e0ee8083085d0216131808504cd05be0ad816f086d016602c89e08b17066c0fd812b16f514de6d3850f048a145c30881971bce175c6fc82cb0783382c1d684b4844706440c34041890e30144eb804116ce0f044ee82f30ba6088a0fbc1f70a6e16746a48d591a86162a0e1c487180e27744ed8bf10432070c6078c228b7b121c2de458583ee16121d9c1f70765140e29b85028487167429b8242873f07dc1cf41938a6e064a25fc487097d08e62d48238843b16a410e42258b520892269c5a909a507b624381ec8c43121c0e141b3835a121c0d941bd890e06f2245c487035a122a24bc487035a125a0f8c1ad0b52121c0f84007835a121c2d480071aa5187e0d684870781127624381ad0939126e0d684870936321a30bc487035a088a106c487035a08320fdc487035a07ea0cdc487035a066a264c00b0991074624385a9035a074228bc1f70a2d0b660fb82d8896f07dc25b43ad83ee0eb2285c59d0a15141e2ce8506848b14dc12242478a6e36b412346158b3a3762308c59d1bb5183e0bd8436868f0d1c1f5404383ba010c0f143bd877a277a306c17d05190e0e1788c788207276406d85a302050d764ed83830b261cac1ae460b858e23044f0834907d5182625d81790389181e20280b502e518164ed846106bb2a141ae460393ce13040df82da8c030b0411f824e881b31ac1548c6c880b101420689f2857327a429482b88bfb2e4432d8b8e8bf714c40be82868bf3058c349826a8bef382c70683151be237d22fac1ad090e0834179822307a6301a2f8c095064117be40185ed914a224a2f5c1a30855179e046829704d5178e6928d490bc334b46888d188bbf351468884b08bb7065c2eac4b50596175a240c92b09022792262c2c706fd002e24384c50bb630142ec85d50015176e0f6800a8bb308645f7459d93ce374c2248dd4890f2ecc0b18bb483ef121c4f341ad835a01044eb859d03ed175e73681c88bab070c0de457d8afa278a2b0c5a50ac1174e1e98bf08ba327941a485cf897211a2012c045004a00d22e6c93b1272061a2e5c2c711820fd20cfc5a5033d04ae5c8812b171d04e609c84548b9301444f045c7809e171601e80348aff15fc4eb45c393c61f7c2f483208b830d1419242ab8556277209cc13908ad162e6ab8d711b06162a2dfc39102e5089e3938186837730641138c1a834f0f4c60383b08337069c0cd81ba8b7b301c0f689dd184e30a410c8c0f17de))) (q (q (ReplayFast.packedGroup 6 0x153c4cb899305fa1e34138434f841a185c179821918090ab645289e282cb377c0b2405980b2169c4ee41659ada36146cb8da70731047e6c582c7118235dc1f684fb0692358428189e51ade141c18a8536823722a444b406b93b2046c506811e80bf017c031826680c313bc27284db13be018403581830f36059213bcd93030b18546d181928307008400c83e30582027c18e416593be008400c82cd013e099c2ae808d0f2e275a035c06113be01a4010801909ca136c277806b14560b341d182670372023402f827713ae0ab4309855c80d713bc26d84e500c201ac4f084ef09ca01a44ec816507a9059e2a7837880d701ac1a7416582c6008400f8019058e23041ba8559014601cc51783ed02ca0d240b3818503050e6612286111bce0db430a81930732368a030c9df0042006427784e50d76277403082cd0ae6019402f85888b23008400c82cd013e15ca036c8a5078901864ef86bb13ba1394277806d00c215ca2c5c06b00e2099a033c06700da099a13bc9d704ee29d41a542278e56089a29bcd8b1caa35dc1f68d830692365c6f785368b13008400c82cd0146030a1a7c9df00e20194133834f0ab915d6010801f003215d21f0c3e113bd15d6166831a825f008400f8b91171e04f409789d70bfa276228acddf0b72379c2ba436d9bbe378c6fd85150a2e065c2eb82cb096a17dc1d6406980d2276c26d84ef06da008400c84e5059a09a418689d70f56277c2ae86bb0ae6277228fc99703310e862c882448733364c28d8d6085af34e416b8d3a872b34ec69c839513c10dae1ca839913e50b5e1cc89e081df147c121406987aa13bc26d84e509e216241d0808d037201a413482e708a62d4c5b28067171e07ec1b6836b058e09dc07782d710ae0c8a2c4c4ef09b60a5c13243c1901234ea16bc55d0dba2fc464c8c811a4a27844498d611a9e362c206818f1886367c7218d7707da0d244f28def05ae202470a8d111a7630bc26483531876313c26781cb09a6136416a84fb0a0612fc24f8e5518ae15cc6318c0518f20ec46478c2503fa30e41128c4b1a3a317c6988c751a8e322c6ac81f31ade08746c18d191b2e34b46d38d43048a355c3088d6b0a1635fc2878d930a2e368c0cb81930bae18541658de9078115d62878df90a2e382c0cb83ad0ba915761f182c1051513b632580279006009a1ffc9e907fe29842364499816e05ca23fcc5f18e9116e4eb8b670b1510ce1d683c98c2216221e0cdf907810c6e12c85ac859b0a5418d405393ba014c3d883cc857722942f7803b02d10a8646083d4846727840d78a5505f108be454889284170bac0a9c2a113bd04ee09d8896826308bc11989f2824b03140638154819b18446f340b181560fba018c125006202c40ae89da8163058c4a382a313c501d63c98943033100c60a9818d0162049427884e709da137403a803109e603344c489e2819b03441ea82c7019902c60b488030162224a092c4e709da13744ef8031024a13cc4b3813113c201cc46a85d08263235409889e482a702c401d412580ee02c645289e280ef00ec4498803055d00c603b8075031a277c26e84ed09ce13cc27889d700621d5c1e34031816204944eb80b102a6277c01887910f3e09a41e4843712fa188c31689e082a7277c1e48437130a262c456889713c204943c6879f04d218b445f88bb0592183c4f2412587ba055c4ee40b1816226244f140b193ae00c4058820b13be275c04a844105820f7403983c9024a27944be81530582275c039892712520a140ae80ab13b627643d781dd0aea0af2105c15b02e504ee44982c7059904964ee84bb0b7a1822058c9df012a11041ee89dd00e602240588125067a2782092c13b12fa0fd412f8153058e276444b87af0ae902c64f284bb0865022623f892b13c900c64ef89d712de0aec1e48073012a0f7422089dd058223544f284bb0c1210cc105847f011200c203bc9df09da139c279807712de02c403b896f12ce137427684e709e6049446a813113c902c64eb83c9057601cc04a83dd0882277416088d513ca12ec304843308d2082c04480b1006300c40b942bb93ae25bc1e488d50c1e2792098c13113ba0f7430781a913b618f431d82bb056b06e4296415f822a288408b4131836e1572092c07311aa17444f040c982c623b203bc07509ba13b427384f309e218fc09289d7026201dc0af80c8826304944eb863f00ea137427684e709e613c403b89e31152224c44b80c913ae22a41e289df012a0ad409889de856b10fc15a844502ba058c4ed86db06f1057e4ef89d7031a05744ed828113c617743ea8168826325a4157815f0262276a15ac2c713c20b441ee82c10c660ad2064c9df13c210dc22d862301921e443cf862d04d1116e4ef8499086e05fc4ef87970c1e18d44f2845b13b2073c12f87e7055e0f740ab89dc8933276c24c862905ce1e4413482630372277c0c68499086e05fc0bd89e508b6278431687e702d20fec43283d48c530f743144499831a1d5c1e34077824a275c4ef84ed09ce13cc0db80770352123424c849513ba276c32180290f2e0f8c31789d8819325b4064462d84ea0fbe1f88a5507dd0b36193805c82bf057c478404383c6010c16641258cd2196c31f807509ba13b427384f309e2033409289e30cb61f74333412582ba276a066c9df13c618b406683d5114a) (ReplayFast.packedGroup 6 0x362c6c685b70cc20c42355c47b0a9505660b681588d53128c11682f2854f1cd439d81868477057411d41dd98d60a9c636410383ba040c2d18a8307f11a9e0bf85a982ba10da2a1cd8b080e363225ac1ad1ac1121e1288000879312d4165434f91820f82121c2f705150906173843e823b353c08e83c8843709045a9834e8327353c1208b53032506b66a78b530482150c12185a9035a121c10d8da08397353c08e81ca86db04741b641f79a9e04740fb404196a6090402045f584822d4c2fa4585823a1612261cd4f098513e66a784f885ab353c16a41b396a606ca245cb530482122a24bcb530482125a0f8cd4f04822d4c2a181f08c3f2d4c30f449d96a6090424e449b96a6090424d419b96a6066a179c24105e5132612084c8801709040058c3f18a907466a7824116a6150c0e84197823a065a165c11d05951a966a78d568d3b090461d469b848230e234ccd4f1ab11a5e459857a8233046422a45db93ca1a844948454800f09046a78b531a4a001a25bc11d096e176a34ac9e30fba1a440b480fb0aa91a46086811111dd1a360bd862e8d0f27a40fc824904a1129625281f2874727a44c583a28d070b1c46083ec8d030d543ee88f6817702ec04581728cff01b41c4406f80de016c24c46398fba14f20acc159086d0f061e089e8855318e44f042a785520a9c0b94241985e0904618438398ae318c1c1467d9a7220a469d45eb898217aa33dc0cd1bf109b613682e28cf31d843394677924e23da2b2c1b10ac919d625382388ce7310c1788c4b08fd19c617285e6841b2d4c4ec8b7d02560832337c949084d19ae29483ce88b72d4c4ec8b7b0bfa08320fdcb5303f6116a334c8a5112519961758d308cbf02a41f5465b8e961d340b441fb83f6066c2fe8b7c8a7b278c45282e28a6f200c29b417993ca14f41a4817888ab0afc54c84548cb3058c47741e3881622140f14653869214c42ce456b93be1e441ee41fd83e631d464541938a86064c24385a9035a086c6d241f38a8607ca0e5c543099631940e58c7909a6323c26c81fd05aa0bac27d8d3100d2351c2878d590ad6161211cc5430471190e2a181fc89a3150c26842238a86072a003c543000d078e111817280f701ec03c81e2870f27941a4838700fe11a231fc251050518f616385cb00ca126231bc9df0d8e0ee2275c9e7088610aa23ac17d08e901961fa806507d5114e4eb88b30b32114a1e4cd191a6618d426a8d5909d635bc27d8d8300d2365c28782450792161231acd330bc509fe13f89e88103092c1d480a7010118b61e58d76889311244f346298c522a7422e408989020222314c839106e23b222ec839106e23ba22bc9e508ae2a7422e46259a7234ec0c085be8c472624312458d93ce163451b82e88c2f118420bca79082d185606d80df0af90a363c5879913e90226044828c8b9f27942e784b90c2701fc21a4611897211d22bac08d0ae9173e2e789e485270a6414989f280d7027c0354609852a05d432741af93c20e2450681ae8bef34e41968d3a8baf2784263805506fd150e64c82e7192d06f62a181bd0baa303a0dec1bd184d175660c8c1b180e290460245c78d261f744768a9d11dd17064f0833d07ea02dc14e45bd8cbe19940c344478722278211dc23b088e183a2c6c4430b1916b60d885148b4f23c454a88f48b13085c10989f280cf17741fd405f80ce162c02f80c28ad735bc7058d831bf2365c12280cc8ac32fc424f89db1846309410c8c050761117e3e7845e8abf06142aecd931b2a0f2c6bb851880b3276c393868f082d015e02c805713b10c5e18b81e08697275c2f286530695132e2658c5718c505360a8814c8a172dec5a9819a8a0f34e44188d3a8a07140c2854247848e142a10ec2470a0d07ce0f9821c83db07b46134543837a30a2285c6110a1508a63088de8844b08942d482291a450bee1128d1e85d7089468e419383261852173c2e713b60bac3d589d684e3017417d41a181b2068200ac01504e10c6e010831a825b04b44f245378d7a1582081c0d90205145606385c689cb150c4ef419d833a157a237c46f13bd05964f4898911aa25ca026c04d02c9133e2b589de83d706e40f5432b8fc2273c195449f897e127a1f0c8a9112d0f064c7841287471d3c2004399931227a21a9c44313c909166d38244855b014401a42718a7a17020d0c54b0d2223c209cc139030d059e4548896823f1f742bc40698a06141a030c06909de136c03089db1456019c2c5811f011a162208fc2ad09de136c034806113b628ac2c5805f17e2058c61784f11c8613944f18d11023d059606381a10b89047e6b08c8113be224c44b85b7025e10340c78d9f18ae0f8462184c916a62d940fd83531876313c26781cb09a6275c70a8803058e34944f08ddf1a9e318c63c8c8f03fa089468e8d3109aa0b540b28b7d16f6230408f863707da35641a48d4713ca34e469d83c1100e0cb41a589290bba059a0b2cd4f07c2310c5b281fb06a630ec6278c6318f2323c0fe82251a3a132426781cb09a6349469884d505aa188424f89d70fba385440182c713c2377c72a820d069e30942518c39094e312c11c8c5f096231d464581f3043a34642f18d2d1ab235146b78d5709fa35ac2818d850a0e365c0b28da70986091469c8d3b078218444038831065a20cc2dc85150a6e37c42a5837911da)) (q (ReplayFast.packedGroup 6 0x17c41a082670c9a277c25984b909820a4c4f289dd11aa169c1bd869f08ae108c4ec837111261ec4001880100ee07fc2a5847b0acd0dee03b8622816301ec4f389df13ae02c43a786808163279c4ef89d713c213044ee84b913ca01ec4548897058e12cc27884f309ba139c2a080cf00ee00ec31183dd05ce115c05883f113b202b41dc837b0acd115e4c483290c7206e420386f880f7279c4ef869913ca229403d88930bde20044f084c113ba0adc0b4855680f72fc433e8b6703f6127c34e89e7114a1a644f283151bde390c62b8c811c2a367c24783bb090a12542498621037a002c62182f1189e13346318c790dfa089444b89e11a4a13044ee8c050762160433981f305f634c426a85e309f211cc1788bf10c4206f46218c4f18c631e437e81fb093e0ec42c0867303e60bec00584cd044a34c426a84f9047e276c17289e5062a37bc7218ddf00f608fc4ed869f0d4e115a03dcd770d3e161c0ae85a90ce201ec34d447393b22dec46084731aee128c33a8d1b1bbe161c35bcd110c791a6e68886250d9d19f634e87dd0d32279418a8def1c86315c4f38c811c2a367c24783bb090a12542498bf10c4206f400589db0c96278469285ef100213044ee8c050d72303c62182f1047e313c2668c6318f21bf41128ddf0d3635dc6b08d1105d634c426a82d50cfa276c0c6853909da03ac2ee86b70c9919f634f8b7b03360ec42c0867303e634642f18d2d0b0e1bc431e867d07221c2a34fc5150d3d1ade1aa852c8d3f0204243469d93ce1a644f283151bde315c6408e151b3e0eec5f88621037a275c5b2864b03f6278469285ef1002127c26089dd180a1ae41d88c430b02313c1c186730dfa07cc17d8d310bc61a744eb869a8d3b35842f48c8117e218840de8c43189e2d940fd849f0b020e0c37e8c570ce607cc17d800b05e213341128d3109aa13e46bb8d830a02390c6888d190d3a19d425182f30b5616c41888d97048a140c2878517032e07241e483ad1c1637e46ef80cc8d3b35dc721863d1bbe161a34dc8a5112e279422b88570d460c8c2ee84ec8abf146c2af469993ce12e44f0468193c215ac35b45878c2a161a250cc431896128438246439b0a365a118cc190462306a31ec3af0d4a3494258453d9886125c178867489a3229429e8a8108790c76010809f06390a9e05585b482f31bd460c40899c020224701401398320a9c60d400f8026003c0bc445f9002117a112c4d10449088e111822489a7134426942218446134a0cbc197044108060cb820089f31a6427c46158d3235c22f4c6991add07b60f6869c837b06f434e45a19922190a2c0cc250d35130e460863c83c307844eb448b8d8a278a22ac9490d010c6e0708614834303740d040158022005212cc01f063508e62f489e2818b11544f24081818a020205dc6c313c501c603880ba83af122c11c41478b421602043c0870149051611f8b91171e051c0a282930985042612c89e5030e152c0eb810908a909664f289290d3e11520e9c25903a51c4e27e8d850e25126e24d82388e371e743c682c8896f01a46cb84b68e330b040ff43a19b0a0e8208cc9e506461b342ee81188207276406d8102811f023c4eb47178a52164a38ac4fb1b061c4e0348d97048a1c1e6f789e51bbe0c542c244a785e61282245c48b05e2129a2d2c5a506011b3647386cc88af21ac43384568dc3216c42f84568387070c34d45618ac21a6a352cd450d491b3e68c87068197032c4f945df8bc61a644f08d770d9e07dc352867d07221c2c2ef447385e611cc60d45bd97222e3c2de813c88d710a43704131826205ca192c32508d51c460c8862488e72fc423989da8e131c2411c415f82be2762387cb6513ae2fc44ed89d916f617f410d470d845237e2385c2390da21c261e884a68e0f34b437841479722051c5c7470585e231d2381c4f309ba098a207cd8b1b1a101c20789f28a17142c0fd851516c911ce179821b08e63062380c03f03c90e1617a83848dfb323c32143478a4a055412883468df7308c34d46f98526099a370c3a90dc11bde050841107d91bd61d58c1a8cbf0ea432f46f384a200540aa46f19a861a922dec1910b791bbe1d882f284970924125815480c7018c03883ee8dc71f74452857b133a1d9c22e853c8dc3029c1f546df82ee0f3a36ec2651456099a36dc2f318991b662b980af05990f4617984a283c7362c6c685b703c50b2e1e882ca8daf346c69641e39112078a36acd7f0da7350c3528d6a872334e41c88d3a8cd705c433546d19832306c116818f054d12760668e4309391b3e6bb8d710b0d0dc61fa83f1067a0dc20f9cc8b03e5161e6c185010a5e01a425bc2450a1e033424ecdf91c160eb425b432586860c9209cc49d047104b609681388b0b143c06685870b091b3647482e28d8b1f744c485ae8d8735b46bf855d1ac1121e243815482bf02ac0af4519826e1462261c50904cd04de25884c2826b04dc09a82e28d7f057c4ec41ad835a07c46bb83cb01dd164e2b4837483c3164c32a81e08d7b1794229412183ce27740c385a302411ae64ef865b0ad51ade26089dc824f061c2a5812706f1187e602861f13b91ab6057831c8c3f187c35646b584c21794191469781f605a22f4c5e90d2d1ace2db81730d63362c2058d8c8d5f09242d446ad85e6174c10d45df9a4a346c69685de8cc3) (q (ReplayFast.packedGroup 6 0x390c6b0808306aa143428482b50c7215542d78145068204b4224844f08a21244241847b09be0efc1d8858100820b1c06780a301520ce401e81b50562169a020cb7b0892367c6218c05114a226c09a8b670082128462b8472825b276c172823f0fba0ad41a084bd096622942d785550c72377c6b08e4317e218840de8c43189e0bc470a89e5062a37bc6028c0f13ba04b417f8949039a18a468886fb02c6312c2f3826b0c4a0a4c2a18d7717e218840de800b190234940e5408380f6279c0bf8ddf047e358472189db0026296c6cf8d7705e20b941a38e1513ca0c546f78bf10c42301460783ff05721144248848308f609441d8803d0b02020c1b98bf10c423014607858113b600f417280831bbe367c1788def052e18946888d25026232021b9c267011a18946928c811a2204c21b0c2fb1a6109f64a484550cb2152c2f3827c83bf0b9411f834111aa262429487dd0c9a098c36e81630cb20a5c2d389491256198c2a58003059a0cf41b0837306e213d412881b105fd033e4ed83ef015e10440b980cf007e077a0bfc8a502fe2764460889682ff08fc1a389e50026279c1dd807b13b6277c4f08a5b06f605fc248812c82ff020428a83390d3e142c357863902fe1b821d5c7110bed07361728c19183607342f383aa86f722941bd434793ce12e44f040a584a20d1c12a80a483b307642a543bf8a2a02040aa43a1835216a215fc54f0a9a05a2158c54b04fb198c0018370847714a4055858f080e0d32009c9d70026192a096c1b1035211f2084c457030d03160d4823a8027275c11c89e713c212e46cf89d713be38543ee83bb00f603144f389e1097a12e425989df180a2fc45b281fb0762275c70a87dd077601ec096827d1bbe11245f88621037a30146078b6503f60ec42c08c511886312c63283bf13c212e44f283151bde34946cf89d70016132c4ee83bb13b6262472181090562358400982f119021bf41118c570ce607cc17d8d3109aa0b542ef8d2d1a223462158c9d7180a2fc45b281fb0762367c08488a50fba10f213ec6390a5a2fc431081bd00163014607858118a2132c6218c4b18ca0efc64086fd04460bc411f8ddf0892279418a8def1a4a20044018d9f13ba22943ee89db037217742b381691ac21a8c13e89dd13ca200440185dd02d21a8c370427d9aee315c33981f305f634c426a85e305aa17a46c1850100d209f46ef8d9f00ee1a4472188071a2234ec098427d883a058c1d08e4309c20902096c9d70fba276c09686710a5a27944f0880110060c9c4ee88a50fba17942ee85670a9e05a40c686a30cbe06c4370842904a2121c053858f056214a4203834c825b173431c40c5825a112413e844917e218840de8c05181e2d940fd83b10b0231446218c4b18ca0efc00584cb0e1e12842d0822513ae27642fe89dd0f622dec4f084b9114a0eec4c48e43057e26247218ddf089227744ec87b11886279418a8def1002200c2ee883902d236346b086a3018a35dc62b82f10946129417d8d1102390afe2bf82f1057e276445288c10bb60ff42be42bf9aee358462b847284fb04d4296412d93ae1f744ed85cd025a14b209ac9dd13b21ec44f28801100622942f285dd0ace05a4351827d0b46152c15f85a70d0a061c09a44739bbe2fc431081bd181e07ec1d8858118a2312c63283bf0016132c2d082251a4a276c25184a505f634c426a85e305aa17a46c1850100d21c1c1228d970a5e16dc3588119045a04e2096c9dd13b21ec44f2880110060c9c45287dd0bca17742b3854f02d20634351827d0cbe168c11f81b1025a11f44b684768483090413143a19bbe37bc69285df0e0e34b41228d1b1b2e19d42db86b10d51004e6ef8bf10c4206f46028c0f16ca07ec1d8858118a2310c6258c65077e34944eb800b0996277445283cb10ee21cc2ed8013030e0e742fb82f30afe12845be8c810b42088c0f9853d09b20bec68d811905aa18d430a8d6b0e25046668d8d110c7904264c48e431bbe11245f88621037a3014607858118a2310c6258c65077e349400584cb107236346b0847313ba200440185dd02d2358441c8d8d0bca26247218ddf1886349445281190bb604242fb82f10b620bcc64084a10dfa07cc1118c5705f613642518d3105aa19d42f18d1b0bd234b427e86f100d235ac1d0870688e735dc62b84730ce6089464081f305f634c426a85e305aa17a438a4671847e142a32fc42d129223dc2a58595103603a407b84648b9b08fc285458f8a5217322c3c1690a9e1a2c477450b86aa26241ff422b8a52094c36f40cb817e032a100c20104550c961288324892714a432f448f85b2360a098cbf10c4206f46218c4f189631941df86fd05d634c400584cb09a6136416a89db03ee072c69685b70d623464116813088f7066c0fd850b16f62d94040833888e70bc45f88621037a310c6278c5718c631e437e8c80820714943438256818b27644f285db1182031408183fd0a95115e398873313e9023e4eb88b30b1e023a211c19b07610fc669882d99a8e17a2098c1f305e61282067c411080e04c203dc9e700f627844ef84b9098227944ee82b70576155a058cde51bea38341d682d9032e0724165839f1c12377c290407b93ce276c24980b1114a01ec4c484f109e613742738541091e125406782e50fba17c4381816313c20b944c488a50fba) (ReplayFast.packedGroup 6 0x11c19388a5112505fe0ab85d90df5011e02389d9085201543f084c1128e22941bf834913ca05fc4eb8281040e16642f285dd0466206c2a781b3065905fe023809b93b201541828406812f056c11e407b9c2a0eb2023c04713ae22a4101804713ae05fc04b81cb09821f8445481a7112e026c163803714d601840f0807b04e1080e4ce85c283c313bc535804b00a208d20e5c1bf036e094204bc7e1008e275c45481a70aa605fc04b879703c213041d481cb0892110c19c89e500a20ac44a386670366061c1ea82c7098a0be40e7882908b220e414041cb93ae22a40d383f083671a3c49488f282ff011c4eb82030fc222a40bf8a6b03660ac402683550cce236419085dd027906ce53581aa834f0c9c2bc417f808e080c3f0817f13ca0ac42b88529089215b4333417f888614940fc413d804e15e202fc08d00bd04ce2b189450ac6265c477412391de0b8419040b393ca14942e840998ce619e44ce865b026623ba023c06d0132110c4f283151bde11445358449114a34440238d9f0406225c44985ef100223046bb8d25128e377c70a82c11c86130462b82f1047e0c141838a2f05ea14a45bd8c81099e15646b086e303361a5462184bf0ada13240de8251099a313c0df80510442318c21384c5046631e41f286fd0ae60bac14c8295023a19240f983350ce62fbc0ab409980da011c10184c100f60b6c30181b7047e11f203dc947114a0b0410184c10a82225c449823f099e17bc04d8801145e14a42ac869506aa01ec02684c504660f942b98299052a0b3432483970a91003e16384c113ca003c0ed404d847e14a4141404780da011c4a388a51a22385404c8a6b08a232046ef84430892367c1018e430fc2130462b82f1047e15a46b086e3188613242668221016608fc64087e109820b1c460809b1aee0132059cd2502460f2c0e581bf00a208cc0598717027a06ec0c0839b004a136440d812505aa16645bd8b67033612fc0de81b3189e1bec1c186730dfa07cc1758d191a6218d469685e902fd048e6928d1114d632041788c570892251c11f86e31886132426682211ac215a4452844313ca0c546ef8def1c861f842608d77024608cc0598717009a04f40dd839b0852206c5bd859903362d9c25f81b3037a1bec62783830ce61bf40f981a683eb0f641ed837e82ff1bc427e8d6b00d236140bf41cb88a229ac224833904a2062c15c83730d1207d20d3c2eb0239048e29484510096014438b833904a202d405483ee809b251c4528d111a4a110c4f283151bbe37bc53584491c86315c2b4871705e204f402581bb1ac21b8c1678c430736132440d84cd0b3208845b381fb097e06f46278c6318f21bf417581cb03e619cc0ab86fb17de06cc0268b7a808f01b402381a706ae1aec11f83d509820b1c091805d0e2d0936293817d0509083634788ec8417149c23a405b8a4e1832023c3d50982069c2628091058e0be40918203047e1c5c00c805b008e0e4c1cb832f114a09342108375047e14a426282c70fc2151c2a08293083e15cc13d80a907ca05dc1068283041600dc1aa85f101d90dd62b883a907e1003e4f28051009614941a4800f070e0cc412884c286e7229401388988137026c05983308657312c23f81f2846b094403081b7046a05ca0d3c203034e15c404b83a907e1069e294823f0096080c45283d5128e224c16388c100f6136c1b94157893e1bec0d3858080f7014411f8541009613041418347012e06340db807b02ae0cac013830302b609342ab84af00c212b40b980c10136189a1a3c5290c7d080e3f084c10406110c27b84e913ca10e41ba8203088627943f0834708722a341dd437593b21644182831906ea27641828055080d0dd64eb879711520f1422a817300061af42a543478406110c4f287e10872248c49283468407107454686c106ea275c45482bb0b320bf20e9c9d90406074a1bac37513b20c142224123813602cc1c5406b93b2048c0354455813602cc0d7441d86ea2764182841d088b276402a8406841b08341bf441d93ae1e5c4548077087d101e4ec842902bd0ff61ab82da87e31304301827d05b50dd60d587e108720dd454683bb9312229403b823b0f5e11021bac7e10872248c49283468477248c4928897117a230c164828d04750dce18c8375016a0dc21a3c8a507aa01dc45e88c3051a10fa158c9d70f2e154c0f0854a84fb06dc0aa423b928a0662106c09102aa06fc13841f798ea16820efc16102e5073617583f0823b34c426a82d51a3234b40fb81cb023a34e469d819110660c420e5cd3109aa0b5468c811d1a5a16dc31281f68393275c2ca8655088906d61dd89e6832f275c5b3820c82ff279418a8ddf1bde07dc3838d77048a0f2c6cb41458fba207209ac625031e17da098c48f1b2d04b61308739076d03ce0cb81c8819f16bc07982e2809b02040268338810724f449188f68027279c00984c113c101ee0ae8156808327743d885a4802727741a3801313ca22942ab89df056e009c449401393c205fc4ed801313ce0d1c4f289dd00f60104172823f0fba262415a834111aa277c25e84b30a522294245863903be13842718083085208ea041c9d90f6201dc44b856f058e09f417f404193b601ec4f3801302fe277c52d84bd0966367c2948d7705e208fc17283471c2a27945f88621180a303c45287dd0776))))) (q (q (q (ReplayFast.packedGroup 6 0x278a033c89700d6276444989e1078a277c53580670f62277400788d513ba13040d188011006024c4f1832902860a8a033c9df0e9e11043c9889300d6276423b80e5112e230c45e84e500cd021e4f089e506920b82033c98b13c618e42ab87dd0a6a0504033814f13e901ae44b89e1078a262c4ef874f007e13c4273823913ae16b403584e5117a191c2208793014e182c4f289e311aa25f416287dd00cd01ae035803f024a063444980270aad01ae4f083c5112e0b1c03589e113ba068c260805501320c140e9406b93be1d3c1e285ad112600fc278880100d6277c2b3855680d707fc160808700d603b20eac6cb0855052e03885728283262c29a897c814f028405380ed8062055205ec1a30ade2772049c9490855024604889de807f00fc4f140918ace0ee2025c9dd03461304025406786420b8c3b1845d029623c2032c3b704d900fe15484f101220af427389df14d6151c2a084f309ba024c4528077114a225c4f082c707ea0fac03280b5015a08d425984c113ba0f742ce82e713b218dc09181d500ce11e41a089d70dba05cc0a08293007e02f40764235914a225c163806505c20fac313837f006605cc13c8161065206e411a4279815a17bc0ea82bb04f202ac4ec863713ba068c215868b050d0b864f089e50b9e12e40ed81730066189a15ec9df114a01dc154809301221f8427884dd09ce13cc53581cb13c2276415e837b13bd0af64f285cf0972115444b84290bae0dfc4ee804910ae0f740b982e701420fdc268858a85670b94166805f02c20c32154c4f10002278214ec8a500ee0f744f0803513b9000622780008533015c0ed429186920192143c94905450a062cc89470dfd09f636582da84eb02b40558366810f0954043426f8952109a0a1c68b028508b662b849a843f27841c08a5b053906ee4ed82b30d7606ec14684168377276c35d82b304f9045660c8c1b045a276c1e989dd0376087a045c27504de045203fc08b00fe0a1a138c171079d012e10a804b041109ae5b389d713b22df4095853c849b229c28f423b83f612fc60786fb07620bcc2508c43092e0bc425242338b2e1812107c525069211ac1eb403580da00d20fac42903b505fe2ee845282ef1d5415d4127873616fa091c8a5004e224a04cc0990551027617c8099813a0dfa04bc797087d017616a84fa80a30b1c2288529047e0ce412880a90db1011e11f851d05320a2a01ac04713b210a401a89d71166251c3ee859900aa076c4f2881b055220cc414879705fa13b414086c10d1223642f281270dfd011e01a89d711660af43cb859905fa13b41f086c10c660f8a01ac03513d2262402384490802229403b4047806a251c3ee88a5047a0b840d54035806a011c26088a5047e14a404d81cb07aa0b1c028837f00ba0d0c0cd81fb16f62d9c04083050b2200dc04b405d9a2200d46408c5705e212fc0de800b099a0884535809b1c2a0f5416381cb1aee229444981ab062a14a411f89470fba08f46cf85410a8e377c260837f0466076c1a1833d1bde017446a8a9d0a9e390c0c58d610aae06fc6218303189e03046318c790dfa0bac0d9857307be0f946c5804d049a0d540f982b5019219cc135820f02ad01761ea82c703b637bc26087dd114a251c1bf833d046634446408c5705e212fc0de800b099a088470a88bd1186072c6bb889303560c5411f823d02fe31441c186fd05d6017440088a51b3e1f746ef80770132390c0f98d61024609341aa8d8b03ea013202ec4cf05821ebc3d8871702660e6c02e881b06ae1bac21f4097837e09c2028c529047e29ac025805102ee0d0c19e8717059a28bc2b98559015205cc04b848682ef014402583d5058e224c294823f0a8229ac2a384c1092619b424381b702ee14fc18183850ab2056c0608173098602dc05c838d09b60a4c148420f85ca2fba0d9c2cd07260a4a0c0c1a30a76083a08ec5ad02a900d6452823b128e22943ee84c1023a01540c084490886113c22889e5024a06cc214808106fe0ce40df833d004a00d4119848910360cb40c78173047e19aa11dc9e9131208ec2248077080108ee4a388a50fba08f417081aa8303047402a84c1085202041bf834307e104766cf89470fba34444ec8b7b033612fc0de800b039635dc0c08449088627946f7831507aa349446188bd1c2a315c17884cd190208840bf8c5107061bf4175811d131210e40418925051a0eea08ecddf1c863584371811c82ff12fc0ab817f17de303c60386bb02a61e2c3768132830308fc45287dd008e13041fe850b07aa003c0c0843908de08ea170c9e90fba0d440b2843911aa23f422f82ae85bf1a2401342cf8d1e24a41bc41e1932627d2099c133132607820c0c9e90982180c16d81b7064904663788119072206040ee86748573264c43a86388013148c218800885630c9c452889a84ff1cac20c427d851a118208fc8b3023d09964ce826484f727a43a7827e84cb251c2e34047808e27a413d8449114a01dc4c48400846b0b34132411d846a047202fc2cd00be05ca13dc04713d206ac452807702c9099e298834908e9050616681410525087e10f8172849b346431a8d330bd213546c184f90a0212da11ec803061508d633981f2840f27cc14982df04cd080e031817283c3199c4928132839723041ea41bf837e09f20d3c30504990676124819c808f) (ReplayFast.packedGroup 6 0x5a2048c75707f6190444b404793be0abc048401d8f2e277a000c33702ae18841a381c3012a301460786fb13c20004193822f13c500060cd8b7b1836306411b89db000205dc075400183f62d944f3819b16f608c4154801d008e10a44f383a7089e0d0c000827906fe15042a3810f0c0e0fca023c047067a0454050827908a20392023c19b16f610a44f381fb16ca06bc1bf8113021e011c22880e4808f066c5bd89e703f62d9430d861d04f215042a389e30102159421589490fba206c023836a81d7279c25e89db03f62d940cd8b7b057a08c407581fb16ca066c5bd845101c903ae0f785410142125424289df022a1e4419e80e5049614e4075864d0a12135c26d89f30806097a0f7c1fb16ca066c5bd861913ce0af412581e506520ffa0f2c3550aa902860cd8b7b014207ec5b282bd0a82151c4ef84050f220184072824b011a0fbc26b864c812b279c0cd8b7b012a27842148055068613041b1837e812b27840fd8b6503362dec4ed89df0f2202044f381a30c320b9c15e80e504960ce404a83a103de0794075863b06aa15521a3c79713bd0cde460815703f62d9430e8896866b277460283d305e50cbe1c186fc85070da45358282808b0114251432d8f1a1e744fa4325858e130c33f89e2863f005c00889e90896095a18bc03302e50c360bb854481db2354076419d889a0672185c4d51a4a34c2183c05509820dfa0bbc42901560d0c0bb42ff83f60ec217ec9dd02fa18aa17ac1cf08d62782179cc0f0df50bbe31889de846f08dc39789da85d3318c63c42c58aae161a09ccc4305e204e214ec2c513ea25fc4be419f853a27a20b4c803033d00c60b4802700610b4e47b8a8711e50b0e0da8278855b27840b98127067e0cc2151c2790b3e0b6a0f4c7b1058207a214ec52505a5098e4f488d50745086e4ee85a30e56096a0f6c23f061907164a482fe834b278421483490bad0516452814483330d2421483f6829b279c1b28602828322cc4cb89430f3a0662092c23f0e2d042e2948370810b27941a4852a80a3094c12a83d6808b07ec0a6403d8bea086c4ed402b86920a8a012c3dd087e11044ee82c100aa07141ab81a513b50036224844309ee13844f289890fba0a744ef82f50bde11244c4844313ca0dec45287dd0106138422884f7089e13a427a807712fa07b4012812507aa276416389e1117a00ac006818b0122277402580508057055401585c1007a1394162894305e500f615a82e50dba098c16681630006012c2d386ab012100964c484f709ea0094174831e804b07b44c48449114a01dc22189e506f61f74270845109ee113c27484f502aa15942e2802502aa00f42b289e1055a277415b8141056a042a012c16907aa278416385c9013200944ee89d905860bbc2ab82b50dba098c042804502c619641b885a708161b3214ec9db04ca251c47782b502c618ec14e89de85eb0354069812285e71e4c12642e9837215520f6c3270bd904360f68c19037a18845f88bef147e306a032c06513c5029e05389e082170434085411982322782170c34713d1040e08189e88063235c0184267898e099a0fac1f513c1013602689e885bb18e44f14235846a277a0a0c6c7028100061d3800085730ae44f142bd86ca16b20abc1570ac1007600e801902290aa6011801f02290a8e29883ec850f13444f14033871200cc1bf427993ce0b6c51b841a837f06fc16e426d9326265c4fa414d8c3e0532134c9e103460c9c26082da8223044434b425d8346276a120c23f052609a211ac3e3152207fa102ca330409087e4a389db13ce15940b841d9858e0f520e9c9db0f2e1aec1ae4181931210020bbc0170022094429483ea82e32524216415f8d96277a0a6cc0513ba276c5f783d30ddd050e1eb82e8827f184c23440318fa2195a007c00f13b6277c01889d913c2278c01a89dd0d760ee43ab8755057500c64ef80310eae05dc4f1409793c212e41a2837e8063277c00789db027e277435d803103fd01e61668173061a01e4327403193be003c4ed813f13ba1aec04b89d70102278421483b909e2139c2798a6b058202ac0af828b0092013c14b829502e600c419e8487016a0fda0a0c75504b904fe00789db13be278c01a89e0823b013c10f40ed8e9e1942053c1af05f201240278173066e055201cc9df0072025c3ab83c6810f00d44f0406793be07541dc4063871a0a4a022c045059900fe0dc8084801f03b440189df10020abc4f08a9b064e019c27884dd09ce13cc53589e3065226243ee81b90b5e0b8c1ea8149001e278c4ef84f1007e019c0768803100227841ea82c709e6137419481b90dba26243ee8a9b05c616bc157832709ce29ac172864d0e06058c07289d90542230c031811d031615940aa803d014e23544f280870692102c2e540a782c61f744c4832712fa19642d38287029e251c49e8807101e250c049842f098212e44ee81d913c9003e4eb85dd09da14d44be885302a2003c1e188c9074a042c1ea8853029e05444eb8149058e278419385a708ba04fc49e880f1286222c0a6840b0f1a0c5c053410b82c6042c120400f9312277c157853512fa05443ee809113ba068c260800f0126047447b810b0e3610fa08ec9df055e14d404882870bd62772076c5ed13c503960408098814f2794148808681330f5c08e406b82e20602033c067114a)) (q (ReplayFast.packedGroup 6 0xb0402380970081029e43a84570259025e43683d4808312e4020404784a6011a012c0a7000a03f44f389df0972018c04b8a8f0ede27740be8024812f001407e88d513d2279c4ef8063015a1124267844113b60b9c05e83d5058e21b40c584b90a4a0d241f683eb09b613bc1d385570b160cec0d7803302de1262033c00500c619041ea4063814e279c4f084b911aa27a44ec80630a9e00140c580ad0892019c1338097069214941ea81d90c161a0c01984ef0295019e4ec80630a9e27841a489e7097223544f48525000a17cc4ef80f901fa02b4483844913ba1ec406085410a8e133c1ee83d500ce07644ed82e70c161a0c25480330662136c27780bf0aae02dc2c581df048103064ef89dd0f6227a413c82a313b604843ec852d13c608fc28540a780da278a04bc9e90a4a279c0df83a703f1018e46c80d10246278a02dc327019d01064f08177002b0d24214833a800b23544f4852713c20cdc4f3890d120e235c22489e313be01b400282db054609744ee804108922354483890d13ce278c4ef89e913c201b4002833705b609742c689db002a015c0fa404193b208fc02083b908da04440f2401593ba277c4f4852713c20aac3d889d903ea013c3d889d90d0e1a34081400591aa27a411f89e711aa27a44f089e313be01b419b890b121a2424483801513b600d404b801513b6277c4f189e113ce00d446a89e90a8e1504224806d0a4e0cdc4868907000a10ac02d89d9014e015c15582c1069202ac198828b0182018a053c907121a279c4ef89e113c601b400a89db006a016c0fa89d8812f025c02b81d903b5025e4f0834913ba1aec293836705560df4232827508520d6c346872b062621bc1a0405b858e27743d882990555001616389df13c627844f3844911aa27a40368337121a241c246805b002a276c4ef89e313c2279c01a890d120e01b400282c10556015c0fa4005800a05ec1da4005858e00544ed89df13c627844f3803513ba1aec46a89e90a8e15040368527066e241c30487dd114a17bc4a3854f0316001430489e1003200cc0538467072e018c3274005863a062c16389e102e60ab4002833f10360dfc19d859700ae05dc1be830e80b7276414c81b280a7018c1cb82cc802b277c4f189e113ce005401a8907121a014c16088d513d2149c483890d13be278c4f089e7006a016c4ec860913ba1aec0368337012e277435d89e10f2e1b944eb846500ae101a04bc18303ea015c02484650dd21b9c3ee88a507aa0ab440d405393be277435d805307c5016e4ef89dd0d761ec417780538dca118a00ac8d5089223644f188d713be01b46408337121a241c5f881c5002a0f544f08e1513ce27a4163834903b600cc1988057036618840138471188606f468882af13d234944f08e4304f63584110805305aa097c0ea40538c42310c0de825f0dfa03141788057069222f4461888f1b3e151c2a08527129212a468880630cca1f7401380530fba377c6218d6100ae23046bb88bd1186315c160811316f60fe40cd80f51896078c62f84fb03fa01a468c8d2d060e360c6cb8245019a0db40c28d931afe35ac3788d3b0a0e016c05183ab0cba09b42d7405b8a4e182c144806102ea049a029c24f06ee0dbc02d80ab000a0c9422389dd09b6094440d87b10dba014c078830107f206e423c87710aaa0c8c1268993020e042200ac9e713d2151c2a089df0a4e278422489d9018627644f4890b121a242448381b1035209444f489e1036206a41a0816b02be277c12e8527054e0b1c013818b0aca0d1404b80150c1200cc02b845502e60c04166809f0c01030e21589490952009c401818b08e20f540628609058e02ac17c803306620dfc027806305160bdc07f80c313c2115437940c382e60184154835501961a5423c80c2838b07144f141d58dfa02520d9c9e709d609744ee87b103aa0c02031c06303650be64f08345067e119c0aa8289009e06cc17c42a790de10a4153434184a2194a0e2c8a5112503261b183d70aca183c0e280c8867727841eb835902a9083617f83d0819f278c3ee8947041a033a19bc9e709722782197cc5f03ed066e0cd86fb0b021754211430b84de303c2c0833517e2108a111c4c904450a7646a829c860f35242f442fd9a92185217dcd4909f10bd617d830a85d70bec69942e985d60c2a167c2eb1a6507ce63b81f2821b0434627400b821a002a0dec1bd189d0abe0de800a807b00f425141fb83f6127a125c1fb097d066e0cd849e8287050c4f341b78496277a0adc1b702b508be11789e4812302444f341578352055a141c7e705e906060c089e880eb266403a425593d214a412a83a905050aa614189e88447132c197822284f7315c17884cc84df066c25f425f98ae0bc4174425d806a0972125c6c7077908de45688928463185c4ed4205860e27820f6c51b0ab902d619e80b507d9058e0b181b90ec618ea0b5c9dd098e05f40f6830500aa08120adc15b02d6114421b422f8a4a0d7a0f7c6a51a4a12c20f6c9dd00aa131c17e4169806a27720b0c9890105055e22885a8821f0b941a040b386a602ca075c9e904f62a841e040a1928e0b3a04ac30b1a220baa048c4b304dd011e293833a807705840f6400180022fc43cb89de803b0e3c0314001803a070c0ab800113be066c5bd89e903f62d9430d861d0c32024401d80470d92) (q (ReplayFast.packedGroup 6 0xcb2041c9df13ca275c46a88ad13ce278c3ee85ed0282262408d832713c201dc16e897d058e05440a7814901060a7419682d107ba0b043d789dd027604944ec84c100aa027208fc9d7023e200c456859906961f744a381c902fe152c09e854f0d120de20b4c9e713be278c4eb89db0f2e047c0ee816913c1075e70a84fd0c8609141238ddf03ad07764ed894713ae16640bf82df054904be00c80210ab228bc2c941199a4a34440d28d191a5a2df46218b6502320774097803c83bb310c5b2805b1896317c68889e113ae07cc378803d01c20772023c04713c1083613880bc83e734940f985bb0231082e6bf801b0da5064e0c98d60834b310c5be819b1896317c0d281fc832306f40c5414b8c7a1bc40a581910a79052e6888d191a5a1adc378814b0459053668c814c82ff05fc4eb414d9a4a34b40a64191832203841ce41dd83ba0eaa0fdcc430d6e1bc401180e103f508062ee857c83bb03741ce411785b2045c011801b03ba07f20facc0503ea2772061cc0513ba2d944ed8bf105fe030a0a6cc4316ca275c378811901c201141ce812f029907ee3688120826b09dc09a86d480af310c2db86b1034a015a0f8c6b5030d075e4f28def03ad030e1e885d30185076e6bb80671ad609146bf81e50cf616e40f8831102ae09dc0798de303b507e617881f683eb276c5f783d30419030e5b289d707a216ac01e80c301be0e720d9cde5036507c60668513062a37c2056c24b015900be10a8211042e084c01741df819a378c0ab81b303bd076e6fa80ed1c1a0eb20ebc67b062a076a077c3611a32042c69680690de2143c03381d6816309dc33a851301de02c20f6c3ad1bca06cc70541db8a1e076a0f2c1a91afe01a40d781e483d735fc0c286d283cb143c122849c833f13ec2cd8069033d076e0ab8e0b03b608020e2c1c50759075e0ab824503ae08020efce0b01e6076e1d680ec83af10cc07641c59c1606c66f181b0832707c46ca81928383148470441bf845214420d9c2291bf503360668510836303346fd41af9b0a36620d4cd8309fd069e6c18d9883331324266418b855e132a0c4ce410a2d056e72083c882af390c28b40ed9c860f22053c871014d014e0cc89e2803b007402940eb8492056a074c24902ad026e16a84fc800b279c002809b01d205f425d8443045e2782074c09b13ce03a44f0400581d6001434988d51316026c07689010b4d03ae00289e7034e276c07589e28137026c002818913ca1d3c4c5869311aa0f5446188bd09ca062c2d3400b801609ea0c4c9e7034e00144f289db13c603ae3a780eb001e062204dc1a701362782002c9e113ce001401a89e2800b278c4f481a913c21f744f384430976276c0d181ab04ce001449582d312920c0c45288928353278c4f081a90fba26744f289e713b6068c26081af064e2004401866f058906be452889283531f744ce89e513ce276c0d189e914d6278426081a9064e20044018093058906a6452889280c70c1403141a793ae08e2033cd770a5e019c6c1410b9aee13fc6c18d6100dd019e03382fc805f042c202802e834b31b414d8c6a8047008c01080bc830b035c06c85f681c3037c07085f68037006400d80bc81d327a43a78263051e06aa05dc0bb030901d6455807481cf03a4073881a833f0914721858483332294171418b8aa201d416441898bda0034134417583de35aa035c06b02e505be1b0811680df3464037416b8db6129a0afcc4b065d05360c880bc829704bc05e40ef8a3203ba037c2eb00dd050e1658e15073d04b600c831c8243315c1788708822f1784183411385e20caa088c3d30db6320462b8c5f02130bc40fe40cb8196061202cc9db128e01641138233030d041e1e58d771afd040e160828a8203008400f801905ce1e3c3cb805f13ad00564f084b9002903fe4f384c104f103f668c82ce81f3275c4ec812b16ce2df464089db07a62fbc62b81d681eb224c193858d13c103461f68a6107e5033e68d83ae819707b44f140c9864e2252061c03d07a204bc0bc40c18382057c4ee40bb9aee02ea05fc525052102f631289e0815b016c19a8bf0811702ac0cc407f980a0c2a037c30700cf34946964063815615dc52185fa80b707ec37d85810baa0bfa02bc675022a0f42028c4a705e207f2023c20f034900be29d840308121622012c9e1000b016c46a89e90a4e009400289e708922184028805b004a019c0318005015a23544f4890d120e1124037802f05820aac4f18057000a21b403189e7056207d2017c063085223544f48527004a019c00280ad13ce1124023802f11aa08fc4f4402f833e095c142828b0752013c045802f028501464ed858d00a211b4038c35505b901be1a484290a4e279c25c8055029a069c182820b04a6014403f811704a20bb4037819880b723544f48449004a016c4f1823f0a16155202dc06700b623544f4800500c6278c0208025153a112408080f90876153c2ff818906660c340f5850b00e2279c05e858c80e309944ed405b91aa27a400280ad00c6278c454802513ce2a74224805b0a9e03e411f89e30892142c2aa405b885200ac4f489e30692010429384b903120c341a0850b02f6193c30880710066016c4ed80bd8fba0322012c0250a9e17bc4f14097804e08da020c525069211aa012c8d513d2279c00280ad00c6062c07e802503fe) (ReplayFast.packedGroup 6 0x279c007858c809f025c03d80f5010d001600289de808f037406f8046804f279c4ef804f13c61d2c3a680270cd1013e4ef800513ba013c4ec89e30aae18dc091404f93c201d44ef800513ba013c35d89db057a0c3421481770d8e1b2436580ab0a52278c45287dd133a155c2bd82870ace06e404282bf0a9e073c14181a107da1bdc18980990672102c00180c2810b10a44f280b302f60292027c04f046901d603a89e30fba0a1c42b855713be00144ee82b706e501d629489e30fba0a1c43c807513ca110c4f082bd011612e405d407d8cf6144c04780f301da027403d8e011c0616e42d98481026901d602789df000a27744ed86bb0469019636b8060809f277c00289dd05821ec44f0806502ee14a40558429009e101c2a280490c5e040c03e80af04a206344f18557004e17b2032c9e3114a02144ef800513ba1ecc3d68a8f056e01d415c85570fba2674018802705c601940a380a704c2254449e86a108ca038c0a240619a220182033c5e100cd00262a384bd0011029605580a4810b27944f084b90886021208fc127032902164f284290156013c04282510b6a278c4ce82dc810f021c0a180f281b334942dd40c78b7635dc06c404f93be00144ee804f018e07a208ecd110105036608b80d9023335dc6b089e30b36069c10581e2815f02bc10141179ac201bc2dd8d6113c6166c0d381eb0621042e08589da822b23041ea40b981720c5a085c59704fd041e3218107035d03be13b80ee821301ec6ef85b281eb377c0e040a39aee199416c806b00d2143c04780f301da027433d82450b36069c2db86b11afe045405186d281df06c404e40cf8cf60272061c15902e5028e2dd816b0211020e067817480c7018c31680828057028c208802a8177021412840b182d607e203dce0d00f50276705807a812f37946fa408f9c2a055a044ce150311021e70a83b281070bec0d4406b85aa06a2033c2fb09f5018e17d84fc80c307bc17e405383de35b2028c6f11ad90136173843e80971e5c04e404783e2278a017c9d7005e277c11f8046808327a40208414805f275c01789df008f22b44f489e3065217b402385dd11be009a023c9e900ee0602020ca9f082500ce1a48032805f278c01789df011e275c02089dd000901062b586b90e9a035201ec9e502fa02ca017c9e10106279c007804d1ac234446408b650496310c0de825f0dfa0bc462b803d015a312c62f81fd00de00bc5be89d90322088417482d51aee367c70a8169008205346b58ddf009500f6026802f13b22d941258c430322344404189e7190208840de825f0dfa0ba40078d6105aa35dc4f18c5713be367c5358e15006a018c0d58bf11bde0c546ef81a500de079408c8d6a805f2d941258c430322344404189e7190208840de825f0dfa0ba4007804d1ac20b546bb89e305e2315c4eb8d9f1c2a05a42fe8d250cca011c688808313ce32045b2824b188606f412f86fd13c6277c692866513ae17f40c8822105d2003c0268d6105aa14a46bb82f118ae367c5358e1502d200d401e81ab025e2fc46f783151bbe016c0178c4b18be07f408b8d1903ca34b46b581fb0de2083422d404793ba3014056803718962fc462f82ff03fa045c68c810b1a5a07ec0338d6b048a35fc12380471aee367c00780411bbe012a023cb7b008e37c418a8ddf019a03bc0ab8d8b1b1a16dc079888902f20eac07684b5032607b2026c9e30fba275c04189e7115a151c2a08a6b001e05a41a7816713b20b1c42b805306460d540dc85dd009a095436e8097074e0f9c00e818d023a0552025c9e51bde0c540f2404796ca092c62181bd07061bf40378d1905d63494061814d008d01060bb8041018a0052023cddf011100be53581ab062a2d941258c43032234446408221037a016c1c186fd05d20b5462584c1034608646bb8d9f0a8e15040078c0700960bfc0288d1900de34b40f28d6b010e1bc45bd802308520154182820900d60184017403d96ca092c62181911a2208840de89e7006a2fc402d83830dfa0ba416a8d771a4a19946258c5f022e06a410c8d9f1c2a275c0ce804716f6116c01e80511bbe07cc68c806900ce35ac1228d7f011237c418a80cd01de055c6c58d8d0b6e015c0798889075604dc07680bb038902266bb8d6b1afe019c12281a900d2076c0f2867b01ae061404485b7081a02c206ac0d509d903be27e827700d2077a043cd111a3234b46218b650296275a041c08302d2275c45680f4810727944eb8d1116ca092c6218191037a38540418c8104420bc40438c5704be1bf417489e3024a358416a80ef03fa317c625805b0002047c5f8412593c6021c1a789d681df377c6bb89e5062a37bc6cf8d1100de27840cf8d8b1b1a16dc44483ab1a4a03ba043c2f11902020c70a89e713be2d941258c43037a278c6b08c5704be1bf404389e71b3e310c5b2824b0796278409289e116ca092c62181911a22088417482d516fa279c03781d71ad6046408d814c810f377c09d81fd034a317c5f88c4b010e0cd209dcd7716ca092c62181911a22088417482d513ca0c546f78d9f00de27840cf8d8b1b1a16dc44483ab1a4a03ba092c1fd034a317c5f88c4b006a0cd208dc03517e10276393868f0d760a02041c9e713ca275c4ef88ad02d2235404181a313ba278c3ee8989023601dc16e897d07ba053c0a489a302c2)))) (q (q (ReplayFast.packedGroup 6 0xcd40f380c3062205bc03f401396f610a405589e7004e278c294823f005e276c17280210b5205742f38043016a004a003c01d004a030c4ec82f500be0174034808b048a166c692816e800301b400f89e70032278462b802718860bc40cc8029037a097c64086fd044a29ac4f1805716fa2dec3d88d25012a00dc0618077180a0cd400380ad05e62fc406086c916ce306460d800101260f5405187370e7a110446188bd04da1a5201bc9e713c232040138c43005206f412f86fd14d615042a38d6113c60bc462b8ddf1b3e05bc022806b13b601a401a803701162d9c12281f500b603c202bc9e70032278462b802718860bc40cc8029037a097c64086fd044a278c6b08ddf1b3e007406182f51a2201bc692805680bf02ac02f407f80ba036203bc17713ce278c017803504ba08ac1df89da80af01ac06380ce808b05dc05580271ac2278c2948ddf005e35dc6cf82e5004215940ae842b1a2212a4037806b00d2022c122859b0a860d341204025980a279c6408027188600a40de825f0dfa315c1788199044a278c00c89e1003a030c17a8d611bbe00bc6bb8d9f1a4a05bc035806901160914078859b023a362c6c686b100ae19d444284230b7a2fc4022803716cd007e4f3801913c2315c0138c4305e2066401481bd04be320437e822513c635846ef802f1b3e02045bd8d25012a0074061816f00d601a404582451a22031a00ec07f0236066a00cc9e713c62294294801d13b603144f0802113b200641d480a900ee182c06480248033377c6cf89e7004e278c00e8bf113b603144f0802116f6066c6408c43005206f404f8d6104be1bf469280c302de01ac034802713ce03141eb8d611a4a05bc25c8349005e0b945358529047e377c6bb8d9f1a2216ec0638245004a006406e81d901721b4c00f83151afe0acc06686b1011100964f3802713c62294062802113b212e41a487dd0a5208fc017835509b60f540ec866d056a172c05f801f016e043c0b94021805e05dc072401d93c21aec4f38541004e278c45287dd0a5200bc010894713c61f743d882ef0a6e133c00e83550d2a1a440698122803b1e2c4f3802713c6229425c834914d615042a387dd0a5208fc017810100da0f540ec80b90cda230c45e8025003a0352010c9d90852194c26d806d01a2007c01040d5838e04ca068c9e713c200240558529004e08fc214802f067a03441f680b708161024313843d09660352078c10713c500a6310824b04de00a45f840b9886a04fc05c838881df0e5416b80bd0a920c62076c947043e276c228809880173204005822109b2017410e850f0006027433d8d9f0489036e06d89db0216016417385f881cf039c1224019847e0062073cd770d66166a071c06f0135038611f8529025d037e69d8805007d0376011801b056501ae035862d0135016e33a811c8003016c0008b6681b301a42cd82450115035e0838d6102e903560dc820681a3109420180d0819f091410e808a80532d9c0148b7c811737bc4f28ddf062a022a061cc57022502ee0fe8c80816727645be812b0475029617282150e01022e28780cf00050226077800280930b1c02489e08007000c0458088808f035c02340a381a60352004c309001102166218084813f0e0c11181d48007000c0794005980e27740028c430219000e0ad800301d901f6001807c811f000c051408b8006023a03bc00304a901d600182a880c3000c18f405380060b8201cc0030ae100ce0018272801f1d5c4f4400d8eaa27a2003c9dd015a01fc5b38b7d0002054a001c9e713c200bc4f1800313ba277c007806d006a276c00680fe8007277c00186c70d76276c54780c1000e279446a800f13c601b44c488a5011600343ee848b12fa0b0c0b880ff00a623da001c00713ca277c00189e30c461d5c3aa82ba804308fc0104003806627640bb80ab010210a44f1806d0005008601080790072276a001c9e3131214a411f89df000e279446a800f0652003445287dd043e122c03b867711de04a40c3843f03fe058c00182c109c61ab2019c9df00660ef404540538a9623fc0524007800e278a024c331053e0cfc02480788073277c0808182800f277c2938027047e0bc403a89db17de278401a89dd180a344431083350d7600e45b382ff0222229405d80d9005e276409580b307a632041358c43037a0e0c37e80fd00c2088c1748063000d00ee14b809f031e276c35d823f072a0b5c070834d044e04040e38230800f277c69283cb0d7600e41e98c81004e229405d826b16fa27645b38c431b3e01dc62b809703fe001c1608053025a041c05e824503a2091c13b80c3036600ec3118df0818706b46b040bb93be01dc1dc40b393c20d244ef81d90926229403a89db006a277435d823f0a4e05dc03b80150d1a07fa03ac9e100da01d2013c027005d017e2a1840f0526090a027c57508220b7201dc513009d00ce3aa81b680430b34172803b00bd007e4f084b90065006600c801f0042017a058c3550aaa041416e40af93c210a410240a581ce0f3407b80a4814f142428e8505001a0da2052c0f1103500fe4f183ab017a21dc2d7843d06aa00fa042c16b0109025e2938608810f0bc462b8c4304de06f412f80868117278c19480fb0245021e0cd815e810b0bc40fb407b988609bc0de807f070630144ee89db17de0f4c21180b080eb) (ReplayFast.packedGroup 6 0x320400a822307061bf417a89dd13b6068c0178d771bbe367c68880fd13c234942dd8007002a276c4f3800113ba27846928d1104322fc46408c07004e310c00c8b7b0846002c18a8121002616ec0008c81004e310c00283830dfa03f411182f51aee377c6cf8065018e00241228069019a000c04e81b1002e006c0c281e304ee35fc08e8d60801700044f3803d13b9001e6f78011000e002c075815d00ce3584052806900de039c03e401193ca0c546f78d11002616ec640802718860004002801503860e0c37e822305ea2fc46ef8c071b3e2dec2118d6100de023c0c28010802f04dc0288d610abd00564ef800113ba279c01a89e0802700044ee89df13ce004c01a89e08027000464080271886070c06140119bbe367c0358119019d002603189e28003277c4f18027188600040e58b7d04de06f44f389e1003a0e0c4ec8d25001234446cf8d61002209140098c810dfa199416c80f10da6030c2dd4011802235840138c430002072c5be826f037a062c68889e10706134c4ec8d250012004c64084d90dfa073403540119b3e140c04580010396279c4f0802f13b2002422180c5010202ac0ec80108027009c11f87dd114a00bc17280230036037401f82cd06aa023412c887905b90046008801480130004009800103960022009c1cb13b100265be82f113c600244ed83d317de066c0138c4313ce278401a8c05084605ac05d40098002278c4f089db128e22943ee823d002600bc4f3808103b202ac004844309720d240088015031a00c42954009804e00044f183cb16fa276c4f389e1006a01ec6888d6118862fbc31081bd03160e0c26982e901c6007c60284231a4a0f4c00481211901004611f8011002e0e9c02985b500e1004e0138c4317de18840de818b13b60f4c0178d1113ce000408a89d916fa04ac4f08d250706134c01089e31ac20f2c4528035005a301403d8b6705d2004c059809b01f2002668885bb1bde367c06b8083048a091c01289e1001200ba012c0290049008600080210002278c452802d16ce276c1e98bef022a2df40cd802718860f544f089e7006a3014211816b0c4206f40c58d110706134c03d82e9112601b41e58d61062a149c11f82f11a4a00bc4ec812b0d76367c62b80bb0b76007c071813901ae020c1228247006603ec0268719025a037c09b855f037e000c04e8ddf036100ce013823f012e278c3ee88a500020ae44f089e70972149c45d88bf13b6251c35d802f06460c6c190887710f20d544cb8059044e15d43c5828d00920b244a8811e804337c401088ad005900860138c4317de18840de818b1a22000408a8b7d03360e0c26989db07a6065c04282e916ce0f5469289e1005e276409588bf13ce367c4f18d61079600d4009809b180a02cc2dd8c570272020c06b8245048e00940108028805b278c4ed804b008e074c1004029826e032a012c70d0a26042400140218002278401782b900420d54058804f07550086011801b004e0b3411f8d3b1a7220b4283802f01ba071c4ed81bb128e0a3412640098036008c16b839513ce009c11f8529001202ac1a680dd007601e200fcd2502dd000600089de803306740034013980a2fbc03d823b02dd002e4ed802f01020af40038339049203ac2ad8073014a1aca003c4c1005e020402a842907ae02641a1837e800327844f1806d0002001c4f289e7004e278c6b08c5718860bc40cc8529047e377c0178d771b3e349400f8d250002001c009801907aa22f446187b113ce278c4528893100217bc1d383a90002001c4f283151bde377c01780770c8a03b4602800b13b61aec17784cf04b61e2c3cc86950e5a078200ccb7b0031007e03a80a7007215b42868449003e3014086825f0042276c5f783d30d76028431082f30b0607dc1128095004a276c4a387dd047e362c6c683110cc2222414a82b501b5009602e8069011609142cd816f03fa3202010c027188634944f3802f13c608fc05385290ada01d428680390892007c602810d04be114462b82f1033200845bd801d0b0607dc1128095004a07f46404025804e310c602810d04be0bc462b89e713c611440108b7b003a160c0fb8d611bbe367c0b7806b00d2022c1228d11018d007e4f3802713c61f746b08c5718860bc40cc8529047e35dc6cf803501c2130412e807701de2fc43378d1116f63204043812904420ba4332801d0186045c16c824500d6140c045401993ce315c0138c4305e2066413781bd13c600741c1858303ee089404a8d251ac2377c6cf80bb02de01ac034808b048a3444063400b87520e9c0178c81004e310c086825f0dfa00246b08529047e35dc17282bd00421594074815d067210b4048816d0bce344425580bd0cca017c098800a802734944f380271ac2278c6ef8c431b3e2df4137801d190206f41c180c3013e1bf40b7806b00d2022c1228d11018d001e4f389e3114a14a411f8443006601841a484b90a160ea42f7806d112607641bf827904fa0b6c10f880113b600b434a81550772133c34689d88003278c00089e70032278462b802718860bc40cc8029037a097c64086fd044a15042a38d6113c614a411f8ddf1aee367c26084b3000e279c24284950032278426081b513ca315c0138c4305e2066401481bd04be320437e822514d6278c6b08ddf1aee367c5be87b11a4a025400986bb0436)) (q (ReplayFast.packedGroup 2 0xbc4f289e10692013c05c40038006001c15d89e280030004020400b80020602004c00102c9001e000800e800b00041cc4003801a00064f189e10002000c4ec88a51182225a000c00113ba0c140178005064e000c0e5800113ba01544f380af08520fa435f4005914a224a001c013004e310c000800513ce) (q (ReplayFast.packedGroup 1 0x1b400489e5097200042998449000a0b744f289e105420f541638349005602e2003c9e713c62784001800b00da00244f284b9000214cc22480050852) (ReplayFast.packedGroup 0 0x277c00389d913ce278c4f080030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420080460000040000004000000000000100490100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420080460000040000004000000000000100490100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420080460000040000004000000000000100490100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 84, 87, 90, 100, 154, 182, 205, 206, 210, 219, 229, 234, 250] 0x4000420080460000040000004000000000000100490100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
